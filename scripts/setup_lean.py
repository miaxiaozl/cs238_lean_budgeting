"""Install repo-local Lean/Mathlib. Requires network, git, curl, and Python 3.11+."""
import os
import platform
import shutil
import subprocess
import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / ".tools"
ELAN_VERSION = "4.2.4"
MATHLIB_REVISION = "db651742f2c631e5b8525e9aabcf3d61ed094a4a"
REPL_REVISION = "6d5b2c3dbfe7f8619d264bbc473ae13ac4aacf17"
TOOLCHAIN = "leanprover/lean4:v4.8.0-rc1"


def main():
    TOOLS.mkdir(exist_ok=True)
    env = os.environ.copy()
    env["ELAN_HOME"] = str(TOOLS / "elan")
    env["XDG_CACHE_HOME"] = str(TOOLS / "cache")
    env["PATH"] = str(TOOLS / "elan/bin") + os.pathsep + env.get("PATH", "")
    elan = TOOLS / "elan/bin/elan"
    if not elan.exists():
        architecture = {"arm64": "aarch64", "aarch64": "aarch64", "x86_64": "x86_64"}[platform.machine()]
        system = {"Darwin": "apple-darwin", "Linux": "unknown-linux-gnu"}[platform.system()]
        archive = TOOLS / "elan-installer.tar.gz"
        url = (f"https://github.com/leanprover/elan/releases/download/v{ELAN_VERSION}/"
               f"elan-{architecture}-{system}.tar.gz")
        subprocess.run(["curl", "-fL", "--retry", "2", url, "-o", str(archive)], check=True)
        # Extract only the expected executable, never archive paths or links.
        with tarfile.open(archive) as package:
            member = next(m for m in package.getmembers() if Path(m.name).name == "elan-init" and m.isfile())
            with package.extractfile(member) as source, (TOOLS / "elan-init").open("wb") as target:
                shutil.copyfileobj(source, target)
        installer = TOOLS / "elan-init"
        installer.chmod(0o755)
        subprocess.run([str(installer), "-y", "--no-modify-path", "--default-toolchain", "none"],
                       env=env, check=True)
    subprocess.run([str(elan), "toolchain", "install", TOOLCHAIN], env=env, check=True)
    project = TOOLS / "mathlib"
    if not project.exists():
        subprocess.run(["git", "clone", "--depth", "1", "--branch", "v4.8.0-rc1",
                        "https://github.com/leanprover-community/mathlib4.git", str(project)], check=True)
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=project, text=True).strip()
    if revision != MATHLIB_REVISION:
        raise RuntimeError(f"Unexpected Mathlib revision {revision}; refusing to modify it")
    lake = str(TOOLS / "elan/bin/lake")
    # The interpreter avoids old Lean's macOS native-linker incompatibility.
    # First build only the modules needed by the interpreted cache downloader.
    subprocess.run([lake, "build", "Cache.Main"], cwd=project, env=env, check=True)
    subprocess.run([lake, "env", "lean", "--run", "Cache/Main.lean", "get"],
                   cwd=project, env=env, check=True)
    if not (project / ".lake/build/lib/Mathlib.olean").exists():
        # This historical cache contains the component modules but omits Mathlib's
        # umbrella module. Compile just that module, without native linking.
        subprocess.run([lake, "env", "lean", "-o", ".lake/build/lib/Mathlib.olean",
                        "-i", ".lake/build/lib/Mathlib.ilean", "Mathlib.lean"],
                       cwd=project, env=env, check=True)
    repl = TOOLS / "repl"
    if not repl.exists():
        subprocess.run(["git", "clone", "--depth", "40", "--branch", "v4.8.0",
                        "https://github.com/leanprover-community/repl.git", str(repl)], check=True)
        subprocess.run(["git", "checkout", REPL_REVISION], cwd=repl, check=True)
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repl, text=True).strip()
    if actual != REPL_REVISION:
        raise RuntimeError(f"Unexpected REPL revision {actual}; refusing to modify it")
    subprocess.run([lake, "build", "REPL"], cwd=repl, env=env, check=True)
    print("Ready. Run: PYTHONPATH=src python3 -m lean_budgeting smoke")


if __name__ == "__main__":
    main()

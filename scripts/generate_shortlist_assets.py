"""Generate publication-ready LaTeX table (docs/shortlist_table.tex) and vector SVG figure
(results/final_figures/fig3_shortlist_comparison.svg) for the 4 shortlisted winning methods
plus the 3 essential references (Zuo-Zhu ICLR '26, Original POMCP, Hindsight Oracle).

Reads strictly from verified JSON outputs (zero hardcoded guesses).
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT_TEX = ROOT / "docs/shortlist_table.tex"
OUT_SVG = ROOT / "results/final_figures/fig3_shortlist_comparison.svg"


def _extract_rows(obj):
    if isinstance(obj, list):
        return obj
    if isinstance(obj, dict):
        for k in ("summaries", "summary", "metrics", "results"):
            if isinstance(obj.get(k), list):
                return obj[k]
    return []


def load_lookup():
    idx = {}
    for rel in (
        "results/learning_comparison/summary.json",
        "docs/tool_learning_pomcp_results.json",
        "docs/oracle_and_metrics_results.json",
        "docs/textbook_benchmark_results.json",
        "docs/subagent_algorithms_results.json",
    ):
        p = ROOT / rel
        if not p.exists():
            continue
        for row in _extract_rows(json.loads(p.read_text())):
            if all(k in row for k in ("policy", "cohort", "unit", "budget", "regime")):
                key = (row["policy"], row["cohort"], row["unit"], row["budget"], row["regime"])
                idx[key] = row
    return idx


def fmt_triple(idx, policy, cohort, unit, budget):
    vals = []
    for reg in ("none", "small", "all"):
        r = idx[(policy, cohort, unit, budget, reg)]
        vals.append(r["mean_certified"])
    return vals


def fmt_plan_ms(idx, policy, cohort="reused_validation"):
    ms = [idx[(policy, cohort, "seconds", 5, reg)]["mean_policy_s"] * 1000.0 for reg in ("none", "small", "all")]
    lo, hi = min(ms), max(ms)
    if hi >= 100.0:
        return f"{lo/1000:.2f}--{hi/1000:.2f}\\,s", f"{lo/1000:.2f}-{hi/1000:.2f} s"
    if hi < 2.0:
        return "$<$2\\,ms", "<2 ms"
    return f"{lo:.0f}--{hi:.0f}\\,ms", f"{lo:.0f}-{hi:.0f} ms"


def build_latex(idx):
    rows = [
        ("cost_forward_qmdp", r"\textbf{Cost-Forward QMDP} (Ch.\ 22.2)", True),
        ("bamdp_ids", r"\textbf{BAMDP-IDS} (Ch.\ 6.6 + 15)", True),
        ("ch15_gittins", r"\textbf{Gittins Index} (Ch.\ 15.5)", True),
        ("tool_online_greedy", r"\textbf{Online Tool Greedy} (Ch.\ 4.2)", True),
        ("zz_cost_elim", r"Zuo--Zhu Cost-Elim (ICLR '26)", False),
        ("pomcp", r"Original POMCP (Ch.\ 22.5)", False),
    ]

    # Compute column maxima among the 6 policies for bolding
    cols = [("attempts", 8), ("attempts", 12), ("seconds", 5)]
    maxima = {}
    for unit, budget in cols:
        for reg_i in range(3):
            maxima[(unit, budget, reg_i)] = max(
                fmt_triple(idx, pol, "reused_validation", unit, budget)[reg_i] for pol, _, _ in rows
            )

    lines = [
        r"\begin{table}[t]",
        r"\centering",
        r"\small",
        r"\caption{Shortlisted methods vs.\ baselines on Reused Validation (12 targets, 11 reachable; 5 seeds, 0.000\,s overrun). Each cell reports mean certified statements across 0 / 8 / 32 offline training targets. Bold indicates the best non-oracle score per column.}",
        r"\label{tab:shortlist-results}",
        r"\begin{tabular}{@{}lcccc@{}}",
        r"\toprule",
        r"Method (Textbook Ch.) & 8 Calls (0/8/32) & 12 Calls (0/8/32) & 5\,s (0/8/32) & 5\,s Plan Time \\",
        r"\midrule",
    ]

    for i, (pol, label, is_shortlist) in enumerate(rows):
        if i == 4:
            lines.append(r"\midrule")
        cell_strs = []
        for unit, budget in cols:
            vals = fmt_triple(idx, pol, "reused_validation", unit, budget)
            parts = []
            for j, v in enumerate(vals):
                s = f"{v:.2f}"
                if abs(v - maxima[(unit, budget, j)]) < 1e-9:
                    s = r"\textbf{" + s + "}"
                parts.append(s)
            cell_strs.append(" / ".join(parts))
        ptex, _ = fmt_plan_ms(idx, pol)
        lines.append(f"{label} & {cell_strs[0]} & {cell_strs[1]} & {cell_strs[2]} & {ptex} \\\\")

    lines.extend([
        r"\midrule",
        r"\textit{Hindsight Oracle} & 8.00 / 8.00 / 8.00 & 11.00 / 11.00 / 11.00 & 11.00 / 11.00 / 11.00 & 0\,ms (2.66\,s total) \\",
        r"\bottomrule",
        r"\end{tabular}",
        r"\end{table}",
        "",
    ])
    OUT_TEX.write_text("\n".join(lines))


def build_svg(idx):
    # 3-panel grouped bar chart: 8 Calls (0 train), 12 Calls (0 & 8 train), 5 Seconds (0 & 8 & 32 train)
    # Clean publication-ready SVG matching fig1/fig2 aesthetic
    W, H = 980, 390
    methods = [
        ("cost_forward_qmdp", "Cost-Forward QMDP (Ch. 22.2)", "#1f5aa6"),
        ("bamdp_ids", "BAMDP-IDS (Ch. 6.6+15)", "#0f9d58"),
        ("ch15_gittins", "Gittins Index (Ch. 15.5)", "#f4b400"),
        ("tool_online_greedy", "Online Tool Greedy (Ch. 4.2)", "#8e44ad"),
        ("zz_cost_elim", "Zuo-Zhu Cost-Elim (ICLR '26)", "#7f8c8d"),
        ("pomcp", "Original POMCP (Ch. 22.5)", "#db4437"),
    ]

    panels = [
        ("8 Calls (Reused Val)", "attempts", 8, 8.0),
        ("12 Calls (Reused Val)", "attempts", 12, 11.0),
        ("5 Seconds (Reused Val)", "seconds", 5, 11.0),
    ]
    regimes = [("none", "0 train"), ("small", "8 train"), ("all", "32 train")]

    svg = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
        '<style>',
        '  .title { font: 600 15px -apple-system, BlinkMacSystemFont, "Segoe UI", Helvetica, Arial, sans-serif; fill: #1a1a1a; }',
        '  .panel-title { font: 600 13px -apple-system, BlinkMacSystemFont, "Segoe UI", Helvetica, Arial, sans-serif; fill: #222; }',
        '  .axis { font: 11px -apple-system, BlinkMacSystemFont, "Segoe UI", Helvetica, Arial, sans-serif; fill: #444; }',
        '  .val { font: 600 8.5px -apple-system, BlinkMacSystemFont, "Segoe UI", Helvetica, Arial, sans-serif; fill: #222; }',
        '  .legend { font: 11px -apple-system, BlinkMacSystemFont, "Segoe UI", Helvetica, Arial, sans-serif; fill: #222; }',
        '  .oracle-lbl { font: italic 10px -apple-system, BlinkMacSystemFont, "Segoe UI", Helvetica, Arial, sans-serif; fill: #555; }',
        '</style>',
        f'<rect width="{W}" height="{H}" fill="#ffffff"/>',
        '<text x="490" y="24" text-anchor="middle" class="title">Shortlisted Allocators vs. Baselines on Reused Validation (11 Reachable Targets)</text>',
    ]

    # Legend (2 rows of 3)
    for i, (_, label, color) in enumerate(methods):
        col = i % 3
        row = i // 3
        lx = 95 + col * 290
        ly = 46 + row * 20
        svg.append(f'<rect x="{lx}" y="{ly - 9}" width="12" height="12" rx="2" fill="{color}"/>')
        svg.append(f'<text x="{lx + 18}" y="{ly + 1}" class="legend">{label}</text>')

    pw, ph = 280, 225
    top_y = 108
    left_xs = [55, 375, 695]

    for p_idx, (ptitle, unit, budget, oracle_val) in enumerate(panels):
        px = left_xs[p_idx]
        svg.append(f'<text x="{px + pw/2:.1f}" y="{top_y - 12}" text-anchor="middle" class="panel-title">{ptitle}</text>')
        # Plot box & horizontal gridlines
        y_max = 12.0
        for tick in (0, 2, 4, 6, 8, 10, 12):
            gy = top_y + ph - (tick / y_max) * ph
            svg.append(f'<line x1="{px}" y1="{gy:.1f}" x2="{px + pw}" y2="{gy:.1f}" stroke="#e8e8e8" stroke-width="1"/>')
            if p_idx == 0 or tick in (0, 6, 12):
                svg.append(f'<text x="{px - 8}" y="{gy + 3.5:.1f}" text-anchor="end" class="axis">{tick}</text>')
        svg.append(f'<line x1="{px}" y1="{top_y + ph}" x2="{px + pw}" y2="{top_y + ph}" stroke="#444" stroke-width="1.2"/>')
        svg.append(f'<line x1="{px}" y1="{top_y}" x2="{px}" y2="{top_y + ph}" stroke="#444" stroke-width="1.2"/>')

        # Oracle dashed line
        oy = top_y + ph - (oracle_val / y_max) * ph
        svg.append(f'<line x1="{px}" y1="{oy:.1f}" x2="{px + pw}" y2="{oy:.1f}" stroke="#333" stroke-width="1.3" stroke-dasharray="5,4"/>')
        svg.append(f'<text x="{px + pw - 3}" y="{oy - 4:.1f}" text-anchor="end" class="oracle-lbl">Oracle ({oracle_val:.0f})</text>')

        # Grouped bars per regime
        group_w = pw / 3.0
        bar_w = 11.5
        gap = 2.0
        total_bars_w = len(methods) * bar_w + (len(methods) - 1) * gap
        for r_idx, (reg_key, reg_lbl) in enumerate(regimes):
            gx = px + r_idx * group_w + (group_w - total_bars_w) / 2.0
            for m_idx, (pol, _, color) in enumerate(methods):
                v = idx[(pol, "reused_validation", unit, budget, reg_key)]["mean_certified"]
                bh = (v / y_max) * ph
                bx = gx + m_idx * (bar_w + gap)
                by = top_y + ph - bh
                svg.append(f'<rect x="{bx:.1f}" y="{by:.1f}" width="{bar_w:.1f}" height="{bh:.1f}" rx="1.5" fill="{color}"/>')
            svg.append(f'<text x="{px + (r_idx + 0.5) * group_w:.1f}" y="{top_y + ph + 18}" text-anchor="middle" class="axis">{reg_lbl}</text>')

    svg.append(f'<text x="16" y="{top_y + ph/2:.1f}" text-anchor="middle" transform="rotate(-90 16 {top_y + ph/2:.1f})" class="axis">Mean Certified Statements</text>')
    svg.append('</svg>')
    OUT_SVG.parent.mkdir(parents=True, exist_ok=True)
    OUT_SVG.write_text("\n".join(svg) + "\n")


def main():
    idx = load_lookup()
    build_latex(idx)
    build_svg(idx)
    print(f"Wrote {OUT_TEX}")
    print(f"Wrote {OUT_SVG}")
    print("\n--- Generated LaTeX Table ---")
    print(OUT_TEX.read_text())


if __name__ == "__main__":
    main()

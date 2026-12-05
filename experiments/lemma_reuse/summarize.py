"""Summarize complete paired live runs. Check the target evidence before plotting."""
import json
import statistics
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_text())


def until(trace, t):
    return max((e["targets"] for e in trace if e["elapsed_s"] <= t), default=0)


def main():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    folder = HERE / "cycle_runs"
    config = read(folder / "config.json")
    count = len(config["targets"])
    groups = {}
    for depth in (1, 2):
        rows = [read(folder / f"{i:02d}_depth{depth}.json") for i in range(config["pairs"])]
        groups[depth] = rows
        for row in rows:
            targets = set(row["targets"])
            seen = set()
            for event in row["trace"]:
                seen.update([event["action"], *event["derived"]])
                assert event["targets"] == len(targets & seen)
            assert targets <= seen
            if depth == 2:
                assert row["trace"][0]["targets"] == 0 and len(row["trace"]) == 2
            else:
                assert len(row["trace"]) == count and all(not r["derived"] for r in row["trace"])
    summary = {}
    median = statistics.median
    for depth, rows in groups.items():
        summary[f"depth{depth}"] = {
            k:median(r[k] for r in rows) for k in ("warm_s","cold_s","setup_s")}
        summary[f"depth{depth}"]["range_warm_s"] = [min(r["warm_s"] for r in rows), max(r["warm_s"] for r in rows)]
        summary[f"depth{depth}"]["counts_at_2_warm_seconds"] = [until(r["trace"], 2.) for r in rows]
    for key in ("warm_s","cold_s"):
        paired = list(zip(groups[1],groups[2]))
        summary[key] = {
            "lookahead_faster_count":sum(b[key]<a[key] for a,b in paired),
            "median_paired_speedup":median(a[key]/b[key] for a,b in paired)}
    for case in ("cycle","period"):
        data = read(HERE / f"{case}_single_process.json")
        names = sorted(data["hashes"])
        pairs = sorted({row["pair"] for row in data["rows"]})
        by_id = {(r["file"],r["pair"]):r["process_s"] for r in data["rows"]}
        summary[case+"_single_process"] = {
            "medians_s":{n:median(by_id[n,i] for i in pairs) for n in names},
            "faster_second":sum(by_id[names[1],i] < by_id[names[0],i] for i in pairs),
            "pairs":len(pairs)}
    for row_path in (HERE / "single_target").glob("*_depth*.json"):
        row = read(row_path)
        assert len(row["trace"])==1 and row["trace"][0]["action"]==row["targets"][0]
    (HERE/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps(summary,indent=2))

    fig, ax = plt.subplots(figsize=(7.3,4.0))
    colors = ["#ad502e","#136260"]
    for (depth, rows), color, label in zip(groups.items(),colors,["One-step greedy","Two-step lookahead"]):
        for row in rows:
            state = 0
            times = []
            for e in row["trace"]:
                if e["targets"] > state:
                    times.extend([e["elapsed_s"]] * (e["targets"]-state))
                    state=e["targets"]
            ax.plot(range(1,count+1),times,color=color,alpha=.21,linewidth=1)
        medians = [median(next(e["elapsed_s"] for e in r["trace"] if e["targets"]>=k) for r in rows)
                   for k in range(1,count+1)]
        ax.plot(range(1,count+1),medians,marker="o",color=color,label=label,linewidth=2.4)
    ax.set(xlabel="Number of target identities certified",ylabel="Elapsed time with Lean loaded (s)",
           title="Time to certify six related identities",xticks=range(1,count+1),ylim=(0,None))
    ax.legend(frameon=False,loc="upper left")
    ax.spines[["top","right"]].set_visible(False)
    ax.grid(axis="y",alpha=.17)
    fig.text(.12,.015,"Thin lines show eight runs of the same example. Bold lines show medians.",fontsize=9)
    fig.tight_layout(rect=(0,.045,1,1))
    fig.savefig(HERE/"certificate_times.png",dpi=180)
    plt.close(fig)


if __name__ == "__main__":
    main()

# Full offline/online comparison tables

Mean certificates across five paired seeds. Both cohorts are reused; ceilings are 7 and 11.

## reused_validation

### 8 attempts

| Method | No offline data | 8 training statements | 32 training statements |
|---|---:|---:|---:|
| Uniform | 2.2 | 2.2 | 2.2 |
| Tool-rate frozen greedy | 2.2 | 5.6 | 7.0 |
| Tool-rate online greedy | 3.2 | 6.2 | 7.0 |
| Tool-rate Thompson | 1.2 | 5.6 | 6.8 |
| Statement-model frozen | 2.8 | 3.4 | 7.0 |
| Statement-model updating | 2.8 | 4.6 | 6.4 |
| POMCP | 2.4 | 5.0 | 5.0 |

### 12 attempts

| Method | No offline data | 8 training statements | 32 training statements |
|---|---:|---:|---:|
| Uniform | 2.8 | 2.8 | 2.8 |
| Tool-rate frozen greedy | 2.8 | 8.0 | 10.6 |
| Tool-rate online greedy | 5.0 | 9.2 | 10.8 |
| Tool-rate Thompson | 2.6 | 8.0 | 10.4 |
| Statement-model frozen | 4.0 | 4.2 | 7.0 |
| Statement-model updating | 4.2 | 6.0 | 7.8 |
| POMCP | 4.2 | 6.4 | 7.6 |

### 5 seconds

| Method | No offline data | 8 training statements | 32 training statements |
|---|---:|---:|---:|
| Uniform | 5.2 | 5.2 | 5.2 |
| Tool-rate frozen greedy | 5.2 | 10.6 | 11.0 |
| Tool-rate online greedy | 7.8 | 10.4 | 11.0 |
| Tool-rate Thompson | 6.4 | 8.6 | 11.0 |
| Statement-model frozen | 6.4 | 7.8 | 8.0 |
| Statement-model updating | 6.6 | 7.8 | 11.0 |
| POMCP | 4.0 | 6.8 | 7.0 |

### 15 seconds

| Method | No offline data | 8 training statements | 32 training statements |
|---|---:|---:|---:|
| Uniform | 11.0 | 11.0 | 11.0 |
| Tool-rate frozen greedy | 11.0 | 11.0 | 11.0 |
| Tool-rate online greedy | 11.0 | 11.0 | 11.0 |
| Tool-rate Thompson | 11.0 | 11.0 | 11.0 |
| Statement-model frozen | 11.0 | 11.0 | 11.0 |
| Statement-model updating | 11.0 | 11.0 | 11.0 |
| POMCP | 10.8 | 11.0 | 11.0 |

## development

### 8 attempts

| Method | No offline data | 8 training statements | 32 training statements |
|---|---:|---:|---:|
| Uniform | 0.6 | 0.6 | 0.6 |
| Tool-rate frozen greedy | 0.6 | 4.0 | 6.0 |
| Tool-rate online greedy | 2.2 | 3.8 | 6.0 |
| Tool-rate Thompson | 2.8 | 3.6 | 5.8 |
| Statement-model frozen | 1.2 | 3.6 | 5.0 |
| Statement-model updating | 1.8 | 4.0 | 5.0 |
| POMCP | 2.2 | 3.2 | 4.6 |

### 12 attempts

| Method | No offline data | 8 training statements | 32 training statements |
|---|---:|---:|---:|
| Uniform | 1.4 | 1.4 | 1.4 |
| Tool-rate frozen greedy | 1.4 | 6.2 | 7.0 |
| Tool-rate online greedy | 2.8 | 6.2 | 7.0 |
| Tool-rate Thompson | 3.6 | 5.4 | 7.0 |
| Statement-model frozen | 1.8 | 5.2 | 7.0 |
| Statement-model updating | 3.2 | 6.2 | 7.0 |
| POMCP | 2.6 | 4.4 | 6.2 |

### 5 seconds

| Method | No offline data | 8 training statements | 32 training statements |
|---|---:|---:|---:|
| Uniform | 6.4 | 6.4 | 6.4 |
| Tool-rate frozen greedy | 6.4 | 7.0 | 7.0 |
| Tool-rate online greedy | 7.0 | 7.0 | 7.0 |
| Tool-rate Thompson | 6.8 | 7.0 | 7.0 |
| Statement-model frozen | 6.4 | 6.6 | 7.0 |
| Statement-model updating | 7.0 | 7.0 | 7.0 |
| POMCP | 4.2 | 5.8 | 7.0 |

### 15 seconds

| Method | No offline data | 8 training statements | 32 training statements |
|---|---:|---:|---:|
| Uniform | 7.0 | 7.0 | 7.0 |
| Tool-rate frozen greedy | 7.0 | 7.0 | 7.0 |
| Tool-rate online greedy | 7.0 | 7.0 | 7.0 |
| Tool-rate Thompson | 7.0 | 7.0 | 7.0 |
| Statement-model frozen | 7.0 | 7.0 | 7.0 |
| Statement-model updating | 7.0 | 7.0 | 7.0 |
| POMCP | 7.0 | 6.4 | 6.8 |

## Matched effects on reused validation

Positive differences favor the updating/planning policy. Wins/ties/losses are paired by seed, not significance tests.

| Budget | Offline data | Policy vs control | Mean difference | Wins / ties / losses |
|---|---|---|---:|---|
| 8 attempts | none | Tool-rate online greedy vs Tool-rate frozen greedy | +1.0 | 4 / 1 / 0 |
| 8 attempts | none | Tool-rate Thompson vs Tool-rate frozen greedy | -1.0 | 1 / 0 / 4 |
| 8 attempts | none | Tool-rate Thompson vs Tool-rate online greedy | -2.0 | 0 / 0 / 5 |
| 8 attempts | none | Statement-model updating vs Statement-model frozen | +0.0 | 2 / 0 / 3 |
| 8 attempts | none | POMCP vs Statement-model updating | -0.4 | 0 / 3 / 2 |
| 8 attempts | small | Tool-rate online greedy vs Tool-rate frozen greedy | +0.6 | 1 / 3 / 1 |
| 8 attempts | small | Tool-rate Thompson vs Tool-rate frozen greedy | +0.0 | 1 / 0 / 4 |
| 8 attempts | small | Tool-rate Thompson vs Tool-rate online greedy | -0.6 | 0 / 2 / 3 |
| 8 attempts | small | Statement-model updating vs Statement-model frozen | +1.2 | 3 / 1 / 1 |
| 8 attempts | small | POMCP vs Statement-model updating | +0.4 | 3 / 1 / 1 |
| 8 attempts | all | Tool-rate online greedy vs Tool-rate frozen greedy | +0.0 | 0 / 5 / 0 |
| 8 attempts | all | Tool-rate Thompson vs Tool-rate frozen greedy | -0.2 | 1 / 2 / 2 |
| 8 attempts | all | Tool-rate Thompson vs Tool-rate online greedy | -0.2 | 1 / 2 / 2 |
| 8 attempts | all | Statement-model updating vs Statement-model frozen | -0.6 | 0 / 2 / 3 |
| 8 attempts | all | POMCP vs Statement-model updating | -1.4 | 0 / 1 / 4 |
| 12 attempts | none | Tool-rate online greedy vs Tool-rate frozen greedy | +2.2 | 5 / 0 / 0 |
| 12 attempts | none | Tool-rate Thompson vs Tool-rate frozen greedy | -0.2 | 2 / 0 / 3 |
| 12 attempts | none | Tool-rate Thompson vs Tool-rate online greedy | -2.4 | 0 / 1 / 4 |
| 12 attempts | none | Statement-model updating vs Statement-model frozen | +0.2 | 2 / 2 / 1 |
| 12 attempts | none | POMCP vs Statement-model updating | +0.0 | 3 / 1 / 1 |
| 12 attempts | small | Tool-rate online greedy vs Tool-rate frozen greedy | +1.2 | 2 / 3 / 0 |
| 12 attempts | small | Tool-rate Thompson vs Tool-rate frozen greedy | +0.0 | 2 / 2 / 1 |
| 12 attempts | small | Tool-rate Thompson vs Tool-rate online greedy | -1.2 | 0 / 2 / 3 |
| 12 attempts | small | Statement-model updating vs Statement-model frozen | +1.8 | 4 / 0 / 1 |
| 12 attempts | small | POMCP vs Statement-model updating | +0.4 | 2 / 1 / 2 |
| 12 attempts | all | Tool-rate online greedy vs Tool-rate frozen greedy | +0.2 | 1 / 4 / 0 |
| 12 attempts | all | Tool-rate Thompson vs Tool-rate frozen greedy | -0.2 | 1 / 3 / 1 |
| 12 attempts | all | Tool-rate Thompson vs Tool-rate online greedy | -0.4 | 0 / 4 / 1 |
| 12 attempts | all | Statement-model updating vs Statement-model frozen | +0.8 | 4 / 1 / 0 |
| 12 attempts | all | POMCP vs Statement-model updating | -0.2 | 1 / 2 / 2 |
| 5 seconds | none | Tool-rate online greedy vs Tool-rate frozen greedy | +2.6 | 3 / 2 / 0 |
| 5 seconds | none | Tool-rate Thompson vs Tool-rate frozen greedy | +1.2 | 4 / 0 / 1 |
| 5 seconds | none | Tool-rate Thompson vs Tool-rate online greedy | -1.4 | 1 / 0 / 4 |
| 5 seconds | none | Statement-model updating vs Statement-model frozen | +0.2 | 2 / 1 / 2 |
| 5 seconds | none | POMCP vs Statement-model updating | -2.6 | 0 / 0 / 5 |
| 5 seconds | small | Tool-rate online greedy vs Tool-rate frozen greedy | -0.2 | 0 / 4 / 1 |
| 5 seconds | small | Tool-rate Thompson vs Tool-rate frozen greedy | -2.0 | 0 / 0 / 5 |
| 5 seconds | small | Tool-rate Thompson vs Tool-rate online greedy | -1.8 | 0 / 0 / 5 |
| 5 seconds | small | Statement-model updating vs Statement-model frozen | +0.0 | 3 / 0 / 2 |
| 5 seconds | small | POMCP vs Statement-model updating | -1.0 | 0 / 2 / 3 |
| 5 seconds | all | Tool-rate online greedy vs Tool-rate frozen greedy | +0.0 | 0 / 5 / 0 |
| 5 seconds | all | Tool-rate Thompson vs Tool-rate frozen greedy | +0.0 | 0 / 5 / 0 |
| 5 seconds | all | Tool-rate Thompson vs Tool-rate online greedy | +0.0 | 0 / 5 / 0 |
| 5 seconds | all | Statement-model updating vs Statement-model frozen | +3.0 | 5 / 0 / 0 |
| 5 seconds | all | POMCP vs Statement-model updating | -4.0 | 0 / 0 / 5 |
| 15 seconds | none | Tool-rate online greedy vs Tool-rate frozen greedy | +0.0 | 0 / 5 / 0 |
| 15 seconds | none | Tool-rate Thompson vs Tool-rate frozen greedy | +0.0 | 0 / 5 / 0 |
| 15 seconds | none | Tool-rate Thompson vs Tool-rate online greedy | +0.0 | 0 / 5 / 0 |
| 15 seconds | none | Statement-model updating vs Statement-model frozen | +0.0 | 0 / 5 / 0 |
| 15 seconds | none | POMCP vs Statement-model updating | -0.2 | 0 / 4 / 1 |
| 15 seconds | small | Tool-rate online greedy vs Tool-rate frozen greedy | +0.0 | 0 / 5 / 0 |
| 15 seconds | small | Tool-rate Thompson vs Tool-rate frozen greedy | +0.0 | 0 / 5 / 0 |
| 15 seconds | small | Tool-rate Thompson vs Tool-rate online greedy | +0.0 | 0 / 5 / 0 |
| 15 seconds | small | Statement-model updating vs Statement-model frozen | +0.0 | 0 / 5 / 0 |
| 15 seconds | small | POMCP vs Statement-model updating | +0.0 | 0 / 5 / 0 |
| 15 seconds | all | Tool-rate online greedy vs Tool-rate frozen greedy | +0.0 | 0 / 5 / 0 |
| 15 seconds | all | Tool-rate Thompson vs Tool-rate frozen greedy | +0.0 | 0 / 5 / 0 |
| 15 seconds | all | Tool-rate Thompson vs Tool-rate online greedy | +0.0 | 0 / 5 / 0 |
| 15 seconds | all | Statement-model updating vs Statement-model frozen | +0.0 | 0 / 5 / 0 |
| 15 seconds | all | POMCP vs Statement-model updating | +0.0 | 0 / 5 / 0 |

## Five-second policy time on reused validation

Mean seconds spent choosing actions and updating estimates; these seconds are included in the budget.

| Method | None | Small | All |
|---|---:|---:|---:|
| Uniform | 0.0001 | 0.0001 | 0.0001 |
| Tool-rate frozen greedy | 0.0013 | 0.0007 | 0.0005 |
| Tool-rate online greedy | 0.0012 | 0.0008 | 0.0006 |
| Tool-rate Thompson | 0.0020 | 0.0016 | 0.0011 |
| Statement-model frozen | 0.0043 | 0.0075 | 0.0063 |
| Statement-model updating | 0.0041 | 0.0066 | 0.0045 |
| POMCP | 1.4635 | 2.0469 | 1.7597 |

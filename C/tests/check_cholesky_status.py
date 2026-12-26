"""Each solve runs in a fresh process because the API exits on failure."""
import subprocess
import sys

binary = sys.argv[1]
checked = 0
def check(args, expected):
    global checked
    result = subprocess.run([binary, *args], capture_output=True, text=True, check=True)
    assert expected in result.stdout, (args, result.stdout, result.stderr)
    checked += 1

for dimension in ('1074', '1075'):
    check(['factor', dimension], 'status=1 upper_triangle_differences=0')
    check(['solve', dimension], 'solution_differences=0')
check(['factor-spd', '2'], 'status=1 upper_triangle_differences=0')
check(['solve-spd', '2'], 'solution_differences=0')
for dimension, pivot, suffix, status in [
    ('1', 'zero', [], 0), ('1', 'minuszero', [], 0),
    ('1', 'nan', [], -1), ('1', 'infinity', [], -1), ('1', 'bad', [], -1),
    ('2', 'zero', [], 0), ('2', 'nan', ['zero-first'], -1),
]:
    check(['factor', dimension, pivot, *suffix], 'status=' + str(status) + ' ')
print(str(checked) + ' Cholesky status and solve cases passed in FE_TONEAREST.')

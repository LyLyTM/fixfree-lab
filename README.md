# fixfree-lab

Mô phỏng chính xác quy mô nhỏ mã nhị phân **fix-free** (không từ mã nào
là tiền tố hay hậu tố của từ mã khác) theo Kamila Szewczyk, *A 2/3
Kraft Bound and Redundancy Guarantees for Binary Fix-Free Codes*
([arXiv:2612.31352v1](https://arxiv.org/abs/2612.31352v1), nộp
18/12/2026). Đã đọc abstract + toàn văn HTML Mục I–VI: phỏng đoán
Kraft-3/4 của Ahlswede–Balkenhol–Khachatrian, các mốc đủ 1/2 (ABK),
5/8 (Yekhanin) và kết quả chính **2/3** (Định lý 4), đầu tự do/đóng
F/Z và bất đẳng thức (5), erasure và Lemma 1, hệ τ (Định nghĩa 1,
Lemma 2, Định lý 5 với bound làm tròn (9)), đồ thị hai phía tô màu
G_u với selection/matching và phép swap Lemma 3–4, thuật toán dựng
Mục V và redundancy Mục VI (Lemma 7, Hệ quả 4, Lemma 8, Định lý 6).
Lab cài nguyên văn các construction (Build đệ quy Mục IV/V-B với bước
mở rộng thay bằng tìm selection tối ưu ưu tiên matching qua min-cost
flow — không phải thuật toán O(m log² m) của bài báo, và bước mở rộng
liệt kê ứng viên nên thực dụng tới độ dài khoảng 15; rút gọn từ dài
Mục V-A; độ dài Lemma 7) và đối chiếu bằng **oracle backtracking
bitmask** tự cài (phá đối xứng bù/đảo trên từ đầu, memo hoá trạng
thái cấm, kiểm tra dung lượng tương lai), thư viện chuẩn thuần. Mọi
tổng Kraft và thống kê đầu F/Z là phân số chính xác.

## Phát hiện chính (số chính xác, quy mô nhỏ)

- **Ngưỡng theo độ dài tối đa chạm đúng họ cản của bài báo**: với
  độ dài ≤ L (L = 4, 5, 6), mọi đa tập độ dài có tổng Kraft ≤ 3/4
  đều dựng được (oracle vét cạn phía (2/3, 3/4 + 2^-L): 34 / 242 /
  3.386 vector, 0 ca không dựng được), và Kraft không dựng được nhỏ
  nhất là đúng **3/4 + 2^-L** (13/16, 25/32, 49/64), đạt bởi cả hai
  họ cản n₁=1 và n₂=2 với 2^(s−2)+1 từ độ dài s. Bớt một từ dài thì
  Kraft = 3/4 và dựng được. Tức ở quy mô này phỏng đoán 3/4 là sắc
  theo từng L, còn mốc 2/3 của bài báo là mốc chứng minh được cho
  mọi độ dài — khoảng hở thật nằm ở độ dài lớn.
- **Build chạy đúng toàn bộ và giữ invariant (24)**: mọi vector độ
  dài L ≤ 6 với Kraft ≤ 2/3 (4.964 vector; L ≤ 5: 450) đều dựng
  được, invariant Z ≤ 2 max(0, μ−1/3) khi μ ≤ 1/2 và F ≤ 1/3 khi
  μ ≥ 1/2 không vi phạm lần nào. Hệ τ tại bound làm tròn (9)
  (11/16 khi L=5) dựng được cho τ = 0..3 trên cả 524 vector. Ví dụ
  (n₂,n₄,n₅)=(1,4,5) của bài báo tái lập nguyên văn: lựa chọn C₄ xấu
  cho |A₅|=4 < 5, lựa chọn tốt cho |A₅|=9, và Build cho đúng phần
  độ dài 4 của bài báo {00, 0101, 0110, 1010, 1111} với
  (μ,F,Z) = (1/2, 1/4, 1/4).
- **Matching chịu lực, selection thôi chưa đủ**: trên C={00}, bốn từ
  độ dài 4 có t=2 (hai erasure tự do) là {0110, 0111, 1110, 1111}
  nhưng erasure trùng nhau nên ΔZ thật = 1/2 thay vì 0 như công thức
  Lemma 1 dự đoán khi thiếu injectivity; chọn theo matching
  {0110, 1111, 0101, 1010} (t = 2,2,1,1) cho ΔZ = 1/4 khớp Lemma 1
  tuyệt đối. Đây là lý do bước mở rộng phải ưu tiên matching trước
  selection. Tương tự mã chọn xấu {000,001,100,0101,0110} có
  min(F,Z) = 5/8 > 1/3 (bound (5) mất tác dụng), trong khi mã Build
  cùng độ dài giữ min(F,Z) ≤ 1/3; trên 300 mã ngẫu nhiên
  max min(F,Z) = 9/64 và slack của (5) chạm 0 tại
  {0, 10001, 100001, 1000001} (μ=71/128, F=0).
- **Greedy**: ngắn-trước-lexicographic hỏng 55/8.349 vector Kraft
  ≤ 3/4 ở L=6, ca hỏng Kraft nhỏ nhất 45/64 (2 từ độ dài 3, 8 từ
  độ dài 5, 13 từ độ dài 6) — vẫn trên 2/3, tức không hỏng ca nào
  trong vùng định lý ở L ≤ 6. Greedy ngắn-trước-tối-đa-available
  **không hỏng ca nào** trong 8.349 vector. Dài-trước hỏng
  406/691 ngay từ Kraft 3/8. Mã prefix canonical chỉ tình cờ
  fix-free 149/449 = 33,2% vector Kraft ≤ 2/3 ở L=5 (70,1% khi
  Kraft ≤ 1/2, 9,4% khi Kraft ≤ 1).
- **Đếm và maximal**: số mã fix-free (theo tập) cho [2,4,4,4,4] là
  504, cho [1,3,3] (Kraft 3/4) chỉ còn 2, cho [3,3,4,4] là 1.014.
  Mã maximal trong vũ trụ độ dài ≤ 3: chỉ có **19** mã, Kraft nằm
  trong [3/4, 1] — maximal ép Kraft tối thiểu đúng 3/4 ở quy mô
  này, kích thước 2..8.
- **Redundancy**: độ dài Lemma 7 (a=2/3) thỏa Kraft ≤ 2/3,
  R_∞ < log₂3 và R < p₁ + ρ(2/3) (ρ(2/3) ≈ 0,671034 < 0,6711) trên
  2.000 phân phối ngẫu nhiên, slack nhỏ nhất của bất đẳng thức
  trung bình là 0,0331. Nhưng độ dài Lemma 7 có thể thua tối ưu
  đúng 1 bit: p = (13/20, 1/4, 1/10) cho độ dài (2,3,4) trong khi
  tối ưu fix-free là (1,2,3). Trên lưới m=3 (bước 1/20), redundancy
  trung bình tối ưu fix-free tệ nhất là 0,581004 tại
  p = (9/10, 1/20, 1/20) độ dài (1,2,3); m=2 tệ nhất 0,919207 tại
  p₁ = 99/100, tiến về 1 khi p₁ → 1 như B(p) của Định lý 6
  (B(3/8) ≈ 0,889316, B(5/8) ≈ 0,795566, B(p) < 1 với p < 1).
- **Từ dài**: rút gọn Mục V-A (bảng U/V, từ dài dạng v^P 0^r v^S)
  kiểm chứng trên 30 danh sách ngẫu nhiên độ dài tới 34, mọi mã
  đều fix-free đúng độ dài prescribed.

## Chạy

```bash
python3 -m unittest discover -s tests        # 28 test, ~30 giây
python3 benchmarks/bench_fixfree.py          # 15 bảng, ~51 giây
```

## Cấu trúc

- `fixfree_lab/core.py` — từ available/blocked, oracle bitmask + đếm
  mã, greedy/canonical, đầu F/Z và erasure (Lemma 1), hệ τ + lift
  Lemma 2 + Build đệ quy (mở rộng bằng min-cost flow ưu tiên
  matching), đồ thị G_u selection/matching/swap Lemma 3, rút gọn từ
  dài Mục V-A, redundancy Lemma 7/Định lý 6 + tối ưu chính xác quy
  mô nhỏ.
- `tests/test_fixfree.py` — 28 test: ví dụ bài báo, họ cản, Build
  toàn bộ L≤5 + invariant, greedy, đẳng thức F/Z, Lemma 1, swap,
  hệ τ, đếm, redundancy, từ dài.
- `benchmarks/bench_fixfree.py` — 15 bảng bằng chứng ở trên.

## English summary

Exact small-case laboratory for binary fix-free codes
(arXiv:2612.31352v1), standard library only. It implements the
paper's constructions (recursive Build for tau-systems with the
extension step realised by exact max-priority matching/selection via
min-cost flow, the long-word reduction, Lemma 7 lengths) and
cross-checks them with a bitmask backtracking oracle. Findings: for
max length L = 4, 5, 6 every length multiset with Kraft sum <= 3/4
is realisable and the smallest infeasible Kraft sum is exactly
3/4 + 2^-L, attained by both obstruction families (n1=1 and n2=2);
Build succeeds on all 4,964 vectors with L <= 6 and Kraft <= 2/3
while preserving invariant (24), and reproduces the paper's example
code exactly; erasure injectivity in Lemma 1 is load-bearing
(predicted dZ = 0, actual 1/2 without it); shortest-first max-available
greedy never fails on 8,349 vectors with Kraft <= 3/4 at L=6 while
lexicographic greedy fails 55 (smallest at Kraft 45/64) and the
canonical prefix code is fix-free only 33.2% of the time at
Kraft <= 2/3; there are only 19 maximal codes with lengths <= 3, all
with Kraft in [3/4, 1]; Lemma 7 lengths can lose exactly 1 bit
against the optimal fix-free lengths, whose worst mean redundancy on
the m=3 grid is 0.581004.

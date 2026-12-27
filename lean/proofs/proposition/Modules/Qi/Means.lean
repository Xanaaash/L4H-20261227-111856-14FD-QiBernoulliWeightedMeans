import Target
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Pi.Bounds

/- Feng Qi, MathOverflow 444490. Remove the geometric growth R from
both coefficient sequences. The odd zeta sum B decreases to one.
Its excess contracts by at least a factor of nine. The alternating
sum A grows fast enough to make the normalized mean strictly increase. -/

noncomputable section
namespace Qi
open Real Finset

def f (n m : ℕ) : ℝ := 1 / (m : ℝ) ^ (2 * (n+1))
def Z (n : ℕ) := ∑' m, f n m
def x (n : ℕ) := (1/4 : ℝ) ^ (n+1)
def B (n : ℕ) := ∑' m, f n (2*m+1)
def A (n : ℕ) := (1-2*x n) * Z n

lemma sf (n : ℕ) : Summable (f n) :=
  (hasSum_zeta_nat (Nat.succ_ne_zero n)).summable

lemma so (n : ℕ) : Summable (fun m => f n (2*m+1)) :=
  (sf n).comp_injective (i := fun m => 2*m+1) (by intro a b h; dsimp at h; omega)

lemma B_eq (n : ℕ) : B n = (1-x n)*Z n := by
  have he : (fun m => f n (2*m)) = fun m => x n * f n m := by
    ext m
    unfold f x
    rw [Nat.cast_mul, mul_pow, Nat.cast_ofNat, pow_mul (2:ℝ), show (2:ℝ)^2=4 by norm_num,
      div_pow, one_pow, div_mul_div_comm, one_mul]
  have hs : Summable (fun m => f n (2*m)) := he.symm ▸ (sf n).mul_left (x n)
  have h := tsum_even_add_odd (f := f n) hs (so n)
  rw [he, tsum_mul_left] at h
  change x n * Z n + B n = Z n at h
  linarith

lemma Z0 : Z 0 ≤ 5/3 := by
  have h : Z 0 = π^2/6 := hasSum_zeta_two.tsum_eq
  nlinarith [pi_pos, pi_lt_d2]

lemma fstep (n m : ℕ) : f (n+1) m = f n m * (1/(m:ℝ)^2) := by
  unfold f
  rw [Nat.mul_add, Nat.mul_one, pow_add, div_mul_div_comm, one_mul]

lemma Bdec (n : ℕ) : B (n+1) ≤ B n := by
  apply (so _).tsum_le_tsum _ (so _)
  intro m
  rw [fstep]
  apply mul_le_of_le_one_right (by unfold f; positivity)
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (one_le_pow₀ (by simp)) |>.trans (by norm_num)

lemma Bmin (n : ℕ) : 1 ≤ B n := by
  unfold B
  rw [(so n).tsum_eq_zero_add, show f n (2*0+1) = 1 by simp [f]]
  exact le_add_of_nonneg_right (tsum_nonneg fun m => by unfold f; positivity)

lemma Bstep (n : ℕ) : B (n+1)-1 ≤ (B n-1)/9 := by
  have ht (i : ℕ) : Summable (fun m => f i (2*(m+1)+1)) :=
    (summable_nat_add_iff 1).mpr (so i)
  have h (i : ℕ) : B i - 1 = ∑' m, f i (2*(m+1)+1) := by
    unfold B
    rw [(so i).tsum_eq_zero_add, show f i (2*0+1) = 1 by simp [f], add_sub_cancel_left]
  rw [h, h, div_eq_mul_one_div, ← tsum_mul_right]
  apply (ht _).tsum_le_tsum _ ((ht _).mul_right _)
  intro m
  rw [fstep]
  apply mul_le_mul_of_nonneg_left _ (by unfold f; positivity)
  apply one_div_le_one_div_of_le (by norm_num)
  push_cast
  nlinarith [(Nat.cast_nonneg (α := ℝ) m)]

lemma Bmax (n : ℕ) : B n - 1 ≤ x n := by
  induction n with
  | zero => rw [B_eq]; norm_num [x]; linarith [Z0]
  | succ n ih =>
    have h : x (n+1) = x n / 4 := by unfold x; rw [pow_succ _ (n+1)]; ring
    rw [h]
    linarith [Bstep n, Bmin n]

lemma Bsmall (n : ℕ) : B (n+1) ≤ 37/36 := by
  induction n with
  | zero =>
    have h := Bmax 0
    norm_num [x] at h
    linarith [Bstep 0]
  | succ n ih => exact (Bdec _).trans ih

lemma xp (n : ℕ) : 0 < x n := by unfold x; positivity
lemma xs (n : ℕ) : x (n+1) = x n / 4 := by unfold x; rw [pow_succ _ (n+1)]; ring
lemma xu (n : ℕ) : x n ≤ 1/4 := by
  simpa [x] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (show 1 ≤ n+1 by omega)

lemma Alo (n : ℕ) : 1-2*x n ≤ A n := by
  have h := Bmin n
  rw [B_eq] at h
  have hz : 0 ≤ Z n := tsum_nonneg fun m => by unfold f; positivity
  have h1 : 1 ≤ Z n := by nlinarith [mul_nonneg (xp n).le hz]
  exact le_mul_of_one_le_right (by linarith [xu n]) h1

lemma Apos (n : ℕ) : 0 < A n := by linarith [Alo n, xu n]

lemma A0 : A 0 ≤ 5/6 := by norm_num [A,x]; linarith [Z0]

lemma Aupper (n : ℕ) : A n ≤ 1-2*x (n+1) := by
  cases n with
  | zero =>
    have h : x 1 = 1/16 := by norm_num [x]
    rw [h]
    linarith [A0]
  | succ n =>
    have h : B (n+1)-1 ≤ x (n+1)/2 := by
      rw [xs]
      linarith [Bstep n, Bmax n, xp n]
    have h1 : 1 ≤ Z (n+1) := by
      have hm := Bmin (n+1)
      rw [B_eq] at hm
      have hz : 0 ≤ Z (n+1) := tsum_nonneg fun m => by unfold f; positivity
      nlinarith [mul_nonneg (xp (n+1)).le hz]
    rw [B_eq] at h
    rw [xs (n+1)]
    unfold A
    nlinarith [mul_le_mul_of_nonneg_left h1 (xp (n+1)).le]

lemma Ainc (n : ℕ) : A n ≤ A (n+1) := (Aupper n).trans (Alo _)

lemma Aloss (n : ℕ) : ((n:ℝ)+1)*(1-A (n+1)) ≤ 1/8 := by
  have h : ((n:ℝ)+1)*(2*x (n+1)) ≤ 1/8 := by
    induction n with
    | zero => norm_num [x]
    | succ n ih =>
      rw [xs (n+1), Nat.cast_succ]
      nlinarith [xp (n+1), mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (xp (n+1)).le]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith [Alo (n+1)]) (by positivity)) h

def S (n : ℕ) := ∑ j ∈ range (n+1), A j * B (n-j+1)

lemma Spos (n : ℕ) : 0 < S n := by
  apply sum_pos
  · intro j _
    exact mul_pos (Apos _) (by linarith [Bmin (n-j+1)])
  · simp

/-- Align equal odd zeta factors and telescope the increments of A. -/
lemma Sstep (n : ℕ) : S n + A (n+1) ≤ S (n+1) := by
  have h : (∑ j ∈ range (n+1), (A (j+1)-A j)) ≤
      (∑ j ∈ range (n+1), A (j+1)*B (n-j+1)) - S n := by
    unfold S
    rw [← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← sub_mul]
    exact le_mul_of_one_le_right (sub_nonneg.mpr (Ainc _)) (Bmin _)
  rw [sum_range_sub] at h
  conv_rhs => unfold S; rw [sum_range_succ']
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  linarith [le_mul_of_one_le_right (Apos 0).le (Bmin (n+1+1))]

lemma tailBound (n : ℕ) : ∑ j ∈ range (n+1), (B (j+1)-1) ≤ 1/32 := by
  have h : (∑ j ∈ range (n+1), (B (j+1)-1)) ≤
      ∑ j ∈ range (n+1), ((9/8:ℝ)*(B (j+1)-B (j+1+1))) := by
    exact sum_le_sum fun j _ => by linarith [Bstep (j+1)]
  rw [← mul_sum, sum_range_sub' (fun j => B (j+1))] at h
  linarith [Bsmall 0, Bmin (n+1+1)]

/-- The loss of at least 1/6 at index zero exceeds the entire odd tail
by at least 13/96, strictly more than the 1/8 needed in Aloss. -/
lemma Supper (n : ℕ) : S n ≤ (n:ℝ)+1-13/96 := by
  have e : (∑ j ∈ range (n+1), (B (n-j+1)-1)) ≤ 1/32 := by
    simpa only [Nat.add_sub_cancel, sum_range_reflect] using
      (sum_range_reflect (fun j => B (j+1)-1) (n+1)).trans_le (tailBound n)
  have h : S n ≤ (∑ j ∈ range (n+1), A j) + ∑ j ∈ range (n+1), (B (n-j+1)-1) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have ha : A j ≤ 1 := by linarith [Aupper j, xp (j+1)]
    nlinarith [Bmin (n-j+1)]
  have t : (∑ j ∈ range n, A (j+1)) ≤ (n:ℝ) := by
    simpa using (sum_le_sum (s := range n) (f := fun j => A (j+1)) (g := fun _ => (1:ℝ))
      fun j _ => by linarith [Aupper (j+1), xp (j+1+1)])
  rw [sum_range_succ'] at h
  linarith [A0]

lemma Savg (n : ℕ) : S n / ((n:ℝ)+1) < S (n+1) / ((n:ℝ)+2) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (Sstep n) (by positivity : 0 ≤ (n:ℝ)+1), Aloss n, Supper n]

def R : ℝ := 4 / π^2

lemma Rp : 0 < R := by unfold R; positivity

lemma T_eq (n : ℕ) : (qiT (n+1) : ℝ) = 2 / (π^2)^(n+1) * Z n := by
  have h := (hasSum_zeta_nat (Nat.succ_ne_zero n)).tsum_eq
  change Z n = _ at h
  have hz : 0 ≤ Z n := tsum_nonneg fun m => by unfold f; positivity
  have h2 := congrArg abs h
  rw [abs_of_nonneg hz, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_pos (by positivity), abs_of_pos (by positivity),
    Nat.abs_cast] at h2
  rw [h2, qiT]
  push_cast
  rw [← pow_mul, show 2*(n+1) = 2*n+1+1 by omega, Nat.add_sub_cancel, pow_succ (2:ℝ) (2*n+1)]
  have := pi_pos
  field_simp

lemma xeq (n : ℕ) : x n = 1 / 4^(n+1) := by simp [x]

lemma D_eq (n : ℕ) : (qiD (n+1) : ℝ) = 2 * R^(n+1) * B n := by
  unfold qiD
  push_cast
  rw [T_eq, B_eq, xeq, pow_mul (2:ℝ), show (2:ℝ)^2 = 4 by norm_num, R, div_pow]
  have := pi_pos
  field_simp

lemma W_eq (n : ℕ) :
    ((2:ℝ)^(2*n+1)-1) * (qiT (n+1) : ℝ) = R^(n+1) * A n := by
  have e : (2:ℝ)^(2*n+1) = 4^(n+1)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0), ← pow_succ, show 2*n+1+1=2*(n+1) by omega,
      pow_mul, show (2:ℝ)^2=4 by norm_num]
  rw [T_eq, e, A, xeq, R, div_pow]
  have := pi_pos
  field_simp

lemma mean_eq (n : ℕ) : (qiMean n : ℝ) = 2 * R^(n+3) * (S n / ((n:ℝ)+1)) := by
  unfold qiMean S
  push_cast
  rw [← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [W_eq, D_eq (n-j+1), show n+3 = (j+1)+(n-j+1+1) by omega, pow_add]
  ring

lemma result (n : ℕ) : qiMean (n+1) / qiMean n > qiD (n+4) / qiD (n+3) := by
  apply (Rat.cast_lt (K := ℝ)).mp
  rw [Rat.cast_div, Rat.cast_div, D_eq (n+3), D_eq (n+2), mean_eq, mean_eq,
    Nat.cast_succ, show (n:ℝ)+1+1 = n+2 by ring, show n+1+3 = n+3+1 by omega,
    pow_succ R (n+3)]
  have hr := Rp
  have hb : 0 < B (n+2) := by linarith [Bmin (n+2)]
  have hs := Spos n
  apply lt_of_le_of_lt (b := R)
  · rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 2 * (R^(n+3)*R) * B (n+2) :=
        mul_le_mul_of_nonneg_left (Bdec (n+2)) (by positivity)
      _ = _ := by ring
  · rw [lt_div_iff₀ (by positivity)]
    calc
      _ = 2*(R^(n+3)*R)*(S n / ((n:ℝ)+1)) := by ring
      _ < _ := mul_lt_mul_of_pos_left (Savg n) (by positivity)

end Qi
end

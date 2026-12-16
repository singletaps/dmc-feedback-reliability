module

public import RateChecks.RecordLimit

/-!
# Every capacity cutoff can fail on binary alphabets

Arithmetic for the entire CZ family. The analytic input about the game
enters separately in depth_rate. All logarithmic heights use base two.
-/

@[expose] public section
namespace RateChecks.Records
noncomputable section

variable {m x R G A B C D L E u v e : ℝ}

def peak (m : ℝ) := (2*m-1)/(2*m+1)
def gap (m : ℝ) := 1/(m*(2*m+1))
def tent (m x : ℝ) := min ((m-1/2)*x) (1-x)

theorem peak_exact (hm : 2 ≤ m) : tent m (2/(2*m+1)) = peak m := by
  have hp : 0 < 2*m+1 := by linarith
  unfold tent peak
  have h : (m-1/2)*(2/(2*m+1)) = 1-2/(2*m+1) := by
    field_simp
    ring
  rw [h,min_self]
  field_simp
  ring

theorem peak_inside (hm : 2 ≤ m) :
    1/(m+1) < 2/(2*m+1) ∧ 2/(2*m+1) < 1/m := by
  have hp : 0 < m := by linarith
  constructor <;> field_simp <;> linarith

theorem depth_left (hm : 2 ≤ m) (hx : x ≤ 1/(m+1)) :
    tent m x ≤ peak m-gap m := by
  have hp : 0 < m := by linarith
  apply (min_le_left _ _).trans
  apply (mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ m-1/2)).trans
  unfold peak gap
  field_simp
  nlinarith only [hm,mul_nonneg (show 0 ≤ m-2 by linarith) (show 0 ≤ 2*m+1 by linarith)]

theorem depth_right (hm : 2 ≤ m) (hx : 1/m ≤ x) :
    tent m x ≤ peak m-gap m := by
  have hp : 0 < m := by linarith
  apply (min_le_right _ _).trans
  apply (sub_le_sub_left hx 1).trans
  unfold peak gap
  field_simp
  linarith

theorem depth_grid {n : ℕ} (hn : 2 ≤ n) (i : ℕ) :
    tent n (i/((n : ℝ)+1)) ≤ peak n-gap n := by
  have hm : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  by_cases h : i ≤ 1
  · have hi : (i : ℝ) ≤ 1 := by exact_mod_cast h
    exact depth_left hm (div_le_div_of_nonneg_right hi (by positivity))
  · have hi : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
    apply depth_right hm
    rw [div_le_div_iff₀ hp (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hi hp.le,hm]

theorem depth_positive (hm : 2 ≤ m) :
    0 < (100*m^2)*gap m-2 := by
  have hp : 0 < m := by linarith
  unfold gap
  rw [sub_pos,← mul_div_assoc,lt_div_iff₀ (by positivity)]
  nlinarith only [hm,mul_nonneg hp.le (show 0 ≤ m-2 by linarith)]

theorem height_error (hN : 0 ≤ L) (hl : L*peak m-1 ≤ A)
    (hr : B ≤ L*tent m x+1) (hg : tent m x ≤ peak m-gap m) :
    L*gap m-2 ≤ A-B := by
  linarith only [hl,hr,mul_le_mul_of_nonneg_left hg hN]

theorem depth_radius (hL : 0 < L) (hg : 0 < G) (hr : R ≤ G^2/(32*L^2)) :
    L*Real.sqrt (2*R) ≤ G/4 := by
  by_cases hp : 0 ≤ 2*R
  · rw [le_div_iff₀ (by positivity)] at hr
    have hx : (L*Real.sqrt (2*R))^2 ≤ (G/4)^2 := by
      rw [mul_pow,Real.sq_sqrt hp]
      linarith only [hr]
    nlinarith only [hx,hg,mul_nonneg hL.le (Real.sqrt_nonneg (2*R))]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hp)]
    linarith

theorem depth_rate (hL : 0 < L) (hg : 0 < G) (hr : R ≤ G^2/(32*L^2))
    (hb : R ≤ G/4) (hc : G ≤ A-B)
    (hu : u ≤ -A+R+L*Real.sqrt (2*R)) (hv : -B ≤ v) :
    G/2 ≤ (R-u)-(R-v) := by
  linarith only [depth_radius hL hg hr,hb,hc,hu,hv]

theorem equal_atom_level (h : A ≤ B) (hu : B ≤ A+e) :
    0 ≤ B-A ∧ B-A ≤ e := by
  constructor <;> linarith

theorem extraction_bound (hR : R = x+v+u) (hu : u < e) :
    R-e ≤ x+v := by
  linarith

end
end RateChecks.Records

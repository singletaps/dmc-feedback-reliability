module

public import RateChecks.LeaderTree

/-!
# A second stopping rule with a moving likelihood threshold

The pair and entropy inequalities in BI are explicit hypotheses. This
module verifies the overdraft, both terminal charges and the tree recursion.
-/

@[expose] public section
namespace RateChecks.Horizon

open Real Finset

variable {a b c x y z d s h L w F Z E R D T B k P : ℝ}

theorem mix_competitors {ι : Type} [Fintype ι] (p f : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (a : ℝ) :
    ∑ i, p i*min a (f i) ≤ min a (∑ i, p i*f i) := by
  apply le_min
  · calc
      _ ≤ ∑ i, p i*a := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (min_le_left _ _) (hp i)
      _ = a := by rw [← sum_mul,hn,one_mul]
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hp i)

theorem entry (hx : x-F ≤ L) (hw : 0 ≤ w) (hf : F ≤ x)
    (ha : a ≤ x+T) : a-(L+T) ≤ w*x+(1-w)*F := by
  linarith only [hx,ha,mul_nonneg hw (sub_nonneg.mpr hf)]

theorem no_loss (hx : x-F ≤ L) (hw : 0 ≤ w) (hf : F ≤ x)
    (ho : b ≤ x-w*(x-y)+(1-w)*T) (hg : L+(1-w)*T ≤ w*(x-y)) :
    b ≤ w*x+(1-w)*F := by
  linarith only [hx,ho,hg,mul_nonneg hw (sub_nonneg.mpr hf)]

theorem horizon_overshoot (ho : a-b ≤ s*(h+1)) (hx : x ≤ a) (hf : b-L ≤ F) :
    x-F ≤ s*h+L+s := by
  linarith

theorem unequal_pair (hw : 0 ≤ w) (hf : F-T ≤ Z) (hh : x-F ≤ s*h+L+s)
    (he : Z-h*b-c ≤ E) :
    w*x+(1-w)*F-T-h*(b+w*s)-c-w*(L+s) ≤ E := by
  linarith only [he,hf,mul_le_mul_of_nonneg_left hh hw]

theorem dual_interior (hf : a-s*x ≤ b) :
    a+(1-x)*s ≤ b+s ∧ a-x*s ≤ b := by
  constructor <;> linarith

/-- The pair stop has no entropy charge. The horizon stop and the full
leaf have a charge T. The amount L also reserves the one-time entry. -/
inductive Routed (Y : Type) [Fintype Y] (B D L T : ℝ) : ℕ → ℝ → ℝ → Prop
  | pair (n : ℕ) (f e : ℝ) (h : exp (f-n*B-L) ≤ e) : Routed Y B D L T n f e
  | late (n : ℕ) (f e : ℝ) (h : exp (f-n*D-T-L) ≤ e) : Routed Y B D L T n f e
  | step (n : ℕ) (f e : ℝ) (g r : Y → ℝ)
      (h₁ : exp (f-D) ≤ ∑ i, exp (g i))
      (h₂ : ∑ i, r i ≤ e)
      (hs : ∀ i, Routed Y B D L T n (g i) (r i)) :
      Routed Y B D L T (n+1) f e

theorem horizon_tree_bound {Y : Type} [Fintype Y] {n : ℕ}
    (ht : 0 ≤ T) (tr : Routed Y B D L T n F E) :
    exp (F-Leader.budget B D T n-L) ≤ E := by
  induction tr with
  | pair n f e h =>
    have hb : n*B ≤ Leader.budget B D T n := le_max_left _ _
    exact le_trans (exp_le_exp.mpr (by linarith only [hb])) h
  | late n f e h =>
    have hb : n*D+T ≤ Leader.budget B D T n := le_max_right _ _
    exact le_trans (exp_le_exp.mpr (by linarith only [hb])) h
  | step n f e g r h₁ h₂ hs ih =>
    calc
      _ ≤ exp ((f-D)+(-Leader.budget B D T n-L)) :=
        exp_le_exp.mpr (by linarith only [Leader.carry_budget (B := B) (D := D) n ht])
      _ = exp (f-D)*exp (-Leader.budget B D T n-L) := exp_add _ _
      _ ≤ (∑ i, exp (g i))*exp (-Leader.budget B D T n-L) :=
        mul_le_mul_of_nonneg_right h₁ (exp_pos _).le
      _ ≤ ∑ i, r i := by
        rw [sum_mul]
        apply sum_le_sum
        intro i _
        rw [← exp_add]
        exact le_trans (exp_le_exp.mpr (by linarith only)) (ih i)
      _ ≤ e := h₂

theorem line_upper (hd : D+(x-1)*R ≤ B)
    (hu : E ≤ max B (D+(x-1)*R)-(P-1)*R) :
    E ≤ B-(P-1)*R := by
  rwa [max_eq_left hd] at hu

theorem slope_squeeze (hr : 0 < R) (hp : x-a ≤ P)
    (hl : B-(x-1)*R ≤ y) (hy : y ≤ E) (hu : E ≤ B-(P-1)*R) :
    x-1-a ≤ (B-E)/R ∧ (B-E)/R ≤ (B-y)/R ∧ (B-y)/R ≤ x-1 := by
  refine ⟨(le_div_iff₀ hr).mpr ?_,div_le_div_of_nonneg_right (by linarith) hr.le,
    (div_le_iff₀ hr).mpr ?_⟩
  · linarith only [hu,mul_le_mul_of_nonneg_right hp hr.le]
  · linarith only [hl]

end RateChecks.Horizon

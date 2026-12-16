module

public import FeedbackDMC.TrackA.ScalarGame
public import RateChecks.RecordLimit
public import RateChecks.RecordMatch

/-!
# Finite-Dimensional Record Game, Genealogy, Strategies, and Mesh Limit (CT §2, CU §2–§3)

Formalizes the deterministic finite-dimensional Record Game of CT §2 with explicit
parent-index genealogy (shared by Track A CV/CW/CT/CX/CY/CZ and Track B DE–DH):
- `Record` (`cloud` and `atom`), `GameState K`, `initState`, sort-free `secondMax`
  and `terminalVal`
- Explicit genealogy moves `ReorgMove`, `MinAssign`, `UpdateMove`
- Recursive `stepVal`, `gameVal`, `V_KD`, `v_K`, `E_game`
- Uniform bounds (`-W.L ≤ V_KD ≤ R ≤ R + ln |Y|`), score-shift equivariance,
  and capacity monotonicity (`V_KD_mono_K`, `v_K_mono_K`)
- Fully adaptive game-tree strategies `MaxStrategy`, `MinStrategy`, `GameTrace`,
  `realizedPayoff`, and minimax achievability / certification theorems
  (`V_KD_achievable`, `V_KD_min_achievable`, `V_KD_lower_of_strategy`,
  `V_KD_upper_of_minStrategy`)
- CU §2 refinement inequality (`gameVal_refine_le`) with delayed atom extraction
  and unnormalized entropy superadditivity
- CU §3 quantitative step-size coupling (`gameVal_step_modulus`) avoiding Berge
  compactness, and inner mesh limit (`tendsto_V_KD_v_K`) via `RateChecks.Records.mesh_value`.
-/

@[expose] public section

namespace FeedbackDMC.TrackA

open Finset BigOperators Filter Topology

lemma fin_ext_val {m n : ℕ} {a b : Fin m} {c d : Fin n}
    (h : c = d) (ha : a.1 = c.1 := by rfl) (hb : b.1 = d.1 := by rfl) : a = b :=
  Fin.ext (ha.trans ((congrArg Fin.val h).trans hb.symm))

/-! ### 1. Records, Game States, and Sort-Free Terminal Payoff -/

/-- A single record in the Record Game: either a `cloud (x, s)` with log-score `x`
    and nonnegative log-size `s`, or a tracked `atom x` with log-score `x`. -/
inductive Record where
  | cloud (x s : ℝ) : Record
  | atom (x : ℝ) : Record

namespace Record

def isCloud : Record → Bool
  | .cloud _ _ => true
  | .atom _ => false

def score : Record → ℝ
  | .cloud x _ => x
  | .atom x => x

def rate : Record → ℝ
  | .cloud _ s => s
  | .atom _ => 0

def upperVal : Record → ℝ
  | .cloud x s => x + s
  | .atom x => x

def shift (c : ℝ) : Record → Record
  | .cloud x s => .cloud (x + c) s
  | .atom x => .atom (x + c)

@[simp] lemma isCloud_shift (c : ℝ) (r : Record) : (r.shift c).isCloud = r.isCloud := by
  cases r <;> rfl

@[simp] lemma score_shift (c : ℝ) (r : Record) : (r.shift c).score = r.score + c := by
  cases r <;> rfl

@[simp] lemma rate_shift (c : ℝ) (r : Record) : (r.shift c).rate = r.rate := by
  cases r <;> rfl

@[simp] lemma upperVal_shift (c : ℝ) (r : Record) : (r.shift c).upperVal = r.upperVal + c := by
  cases r with
  | cloud x s => simp [upperVal, shift]; ring
  | atom x => rfl

end Record

/-- Valid state of the capacity-`K` Record Game. -/
structure GameState (K : ℕ) where
  recs : List Record
  len_pos : 1 ≤ recs.length
  len_le : recs.length ≤ K
  has_cloud : ∃ c ∈ recs, c.isCloud = true
  rate_nonneg : ∀ x s, Record.cloud x s ∈ recs → 0 ≤ s

namespace GameState

variable {K : ℕ}

lemma fin_nonempty (st : GameState K) : (Finset.univ : Finset (Fin st.recs.length)).Nonempty :=
  Finset.univ_nonempty_iff.mpr ⟨⟨0, st.len_pos⟩⟩

lemma exists_cloud_idx (st : GameState K) :
    ∃ i : Fin st.recs.length, (st.recs[i]).isCloud = true := by
  obtain ⟨c, hmem, hcloud⟩ := st.has_cloud
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
  exact ⟨i, hcloud⟩

lemma rate_nonneg_of_get (st : GameState K) (i : Fin st.recs.length) {x s : ℝ}
    (h : st.recs[i] = Record.cloud x s) : 0 ≤ s := by
  apply st.rate_nonneg x s
  rw [← h]
  exact List.getElem_mem i.2

lemma rate_nonneg_idx (st : GameState K) (i : Fin st.recs.length) : 0 ≤ (st.recs[i]).rate := by
  cases h : st.recs[i] with
  | cloud x s => exact st.rate_nonneg_of_get i h
  | atom x => simp [Record.rate]

/-- Cast a `GameState K₁` to `GameState K₂` when `K₁ ≤ K₂`. -/
def castK {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (st : GameState K₁) : GameState K₂ where
  recs := st.recs
  len_pos := st.len_pos
  len_le := st.len_le.trans hK
  has_cloud := st.has_cloud
  rate_nonneg := st.rate_nonneg

/-- Shift all record scores in `st` by a constant `c`. -/
def shift (c : ℝ) (st : GameState K) : GameState K where
  recs := st.recs.map (Record.shift c)
  len_pos := by simpa using st.len_pos
  len_le := by simpa using st.len_le
  has_cloud := by
    obtain ⟨r, hr, hc⟩ := st.has_cloud
    exact ⟨r.shift c, List.mem_map_of_mem hr, by simpa using hc⟩
  rate_nonneg := by
    intro x s hmem
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp hmem
    cases r with
    | cloud x0 s0 =>
      simp only [Record.shift, Record.cloud.injEq] at heq
      rcases heq with ⟨_, rfl⟩
      exact st.rate_nonneg x0 s0 hr
    | atom x0 => simp [Record.shift] at heq

lemma shift_length (c : ℝ) (st : GameState K) :
    (st.shift c).recs.length = st.recs.length := List.length_map _

lemma shift_get (c : ℝ) (st : GameState K) (i : Fin (st.shift c).recs.length) :
    (st.shift c).recs[i] = (st.recs[i.cast (st.shift_length c)]).shift c :=
  List.getElem_map (f := Record.shift c) (l := st.recs) (i := i.1)

/-- Minimum score across all records in `st`. -/
noncomputable def minScore (st : GameState K) : ℝ :=
  Finset.univ.inf' st.fin_nonempty (fun i : Fin st.recs.length => (st.recs[i]).score)

/-- Maximum `x + s` (clouds) or `x` (atoms) across all records in `st`. -/
noncomputable def stateUpper (st : GameState K) : ℝ :=
  Finset.univ.sup' st.fin_nonempty (fun i : Fin st.recs.length => (st.recs[i]).upperVal)

lemma minScore_le_score (st : GameState K) (i : Fin st.recs.length) :
    st.minScore ≤ (st.recs[i]).score :=
  Finset.inf'_le (fun j : Fin st.recs.length => (st.recs[j]).score) (Finset.mem_univ i)

lemma le_minScore_iff (st : GameState K) (m : ℝ) :
    m ≤ st.minScore ↔ ∀ i : Fin st.recs.length, m ≤ (st.recs[i]).score := by
  unfold minScore
  rw [Finset.le_inf'_iff]
  simp

lemma upperVal_le_stateUpper (st : GameState K) (i : Fin st.recs.length) :
    (st.recs[i]).upperVal ≤ st.stateUpper :=
  Finset.le_sup' (fun j : Fin st.recs.length => (st.recs[j]).upperVal) (Finset.mem_univ i)

lemma stateUpper_le_iff (st : GameState K) (M : ℝ) :
    st.stateUpper ≤ M ↔ ∀ i : Fin st.recs.length, (st.recs[i]).upperVal ≤ M := by
  unfold stateUpper
  rw [Finset.sup'_le_iff]
  simp

end GameState

/-- Initial state of the Record Game: a single cloud `(0, R)`. -/
def initState (K : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R) : GameState K where
  recs := [Record.cloud 0 R]
  len_pos := by simp
  len_le := by simpa using hK
  has_cloud := ⟨Record.cloud 0 R, List.mem_singleton_self _, rfl⟩
  rate_nonneg := by
    intro x s h
    have heq := List.mem_singleton.mp h
    cases heq
    exact hR

/-- Cloud index finset in `st`. -/
def cloudIndices {K : ℕ} (st : GameState K) : Finset (Fin st.recs.length) :=
  Finset.univ.filter (fun i : Fin st.recs.length => (st.recs[i]).isCloud = true)

lemma cloudIndices_nonempty {K : ℕ} (st : GameState K) : (cloudIndices st).Nonempty := by
  obtain ⟨i, hi⟩ := st.exists_cloud_idx
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Maximum `x + s` over all clouds in `st`. -/
noncomputable def cloudMax {K : ℕ} (st : GameState K) : ℝ :=
  (cloudIndices st).sup' (cloudIndices_nonempty st) (fun i => (st.recs[i]).upperVal)

/-- Ordered pairs of distinct atom indices in `st`. -/
def atomPairs {K : ℕ} (st : GameState K) : Finset (Fin st.recs.length × Fin st.recs.length) :=
  Finset.univ.filter (fun p =>
    p.1 ≠ p.2 ∧ (st.recs[p.1]).isCloud = false ∧ (st.recs[p.2]).isCloud = false)

/-- Sort-free second-largest atom score `max_{i ≠ j} min(x_i, x_j)`, or `none` if `< 2` atoms. -/
noncomputable def secondMax {K : ℕ} (st : GameState K) : Option ℝ :=
  if h : (atomPairs st).Nonempty then
    some ((atomPairs st).sup' h (fun p => min (st.recs[p.1]).score (st.recs[p.2]).score))
  else none

/-- Terminal payoff `g(st) = max(max_{cloud} (x + s), secondMax_{atom} x)`. -/
noncomputable def terminalVal {K : ℕ} (st : GameState K) : ℝ :=
  match secondMax st with
  | some v => max (cloudMax st) v
  | none => cloudMax st

lemma le_terminalVal_of_cloud {K : ℕ} (st : GameState K) (i : Fin st.recs.length) {x s : ℝ}
    (h : st.recs[i] = Record.cloud x s) : x + s ≤ terminalVal st := by
  have hmem : i ∈ cloudIndices st := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    change (st.recs[i]).isCloud = true
    rw [h]; rfl
  have hcm : x + s ≤ cloudMax st := by
    have h1 := Finset.le_sup' (f := fun j : Fin st.recs.length => (st.recs[j]).upperVal) hmem
    have hval : (st.recs[i]).upperVal = x + s := by rw [h]; rfl
    unfold cloudMax
    exact hval ▸ h1
  unfold terminalVal
  cases secondMax st with
  | none => exact hcm
  | some v => exact hcm.trans (le_max_left _ _)

lemma le_terminalVal_of_atoms {K : ℕ} (st : GameState K) {i j : Fin st.recs.length}
    (hne : i ≠ j) {x₁ x₂ : ℝ} (hi : st.recs[i] = Record.atom x₁) (hj : st.recs[j] = Record.atom x₂) :
    min x₁ x₂ ≤ terminalVal st := by
  have hmem : (i, j) ∈ atomPairs st := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hne, ?_, ?_⟩
    · change (st.recs[i]).isCloud = false; rw [hi]; rfl
    · change (st.recs[j]).isCloud = false; rw [hj]; rfl
  have hne_ap : (atomPairs st).Nonempty := ⟨(i, j), hmem⟩
  unfold terminalVal secondMax
  simp only [hne_ap, ↓reduceDIte]
  refine le_trans ?_ (le_max_right _ _)
  have h1 := Finset.le_sup' (f := fun p : Fin st.recs.length × Fin st.recs.length =>
    min (st.recs[p.1]).score (st.recs[p.2]).score) hmem
  have hval : min (st.recs[i]).score (st.recs[j]).score = min x₁ x₂ := by rw [hi, hj]; rfl
  exact hval ▸ h1

lemma terminalVal_le_iff {K : ℕ} (st : GameState K) (M : ℝ) :
    terminalVal st ≤ M ↔
      (∀ (i : Fin st.recs.length) (x s : ℝ), st.recs[i] = Record.cloud x s → x + s ≤ M) ∧
      (∀ (i j : Fin st.recs.length) (x₁ x₂ : ℝ),
        i ≠ j → st.recs[i] = Record.atom x₁ → st.recs[j] = Record.atom x₂ → min x₁ x₂ ≤ M) := by
  constructor
  · intro h
    refine ⟨fun i x s hi => (le_terminalVal_of_cloud st i hi).trans h,
      fun i j x₁ x₂ hne hi hj => (le_terminalVal_of_atoms st hne hi hj).trans h⟩
  · rintro ⟨hcl, hat⟩
    have hcm : cloudMax st ≤ M := by
      unfold cloudMax
      rw [Finset.sup'_le_iff]
      intro i hi
      have hci : (st.recs[i]).isCloud = true := (Finset.mem_filter.mp hi).2
      cases h : st.recs[i] with
      | cloud x s => simpa [Record.upperVal] using hcl i x s h
      | atom x => simp [h, Record.isCloud] at hci
    unfold terminalVal secondMax
    split_ifs with hap
    · dsimp only
      refine max_le hcm ?_
      rw [Finset.sup'_le_iff]
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      cases h1 : st.recs[p.1] with
      | cloud _ _ => simp [h1, Record.isCloud] at hp'
      | atom x₁ =>
        cases h2 : st.recs[p.2] with
        | cloud _ _ => simp [h2, Record.isCloud] at hp'
        | atom x₂ => simpa [Record.score] using hat p.1 p.2 x₁ x₂ hp'.1 h1 h2
    · exact hcm

lemma minScore_le_terminalVal {K : ℕ} (st : GameState K) : st.minScore ≤ terminalVal st := by
  obtain ⟨i, hi⟩ := st.exists_cloud_idx
  cases h : st.recs[i] with
  | cloud x s =>
    have hms := st.minScore_le_score i
    rw [h] at hms
    have hs := st.rate_nonneg_of_get i h
    have ht := le_terminalVal_of_cloud st i h
    dsimp [Record.score] at hms
    linarith
  | atom _ => simp [h, Record.isCloud] at hi

lemma terminalVal_le_stateUpper {K : ℕ} (st : GameState K) : terminalVal st ≤ st.stateUpper := by
  rw [terminalVal_le_iff]
  constructor
  · intro i x s hi
    have h := st.upperVal_le_stateUpper i
    simpa [hi, Record.upperVal] using h
  · intro i _ x₁ _ _ hi _
    have h := st.upperVal_le_stateUpper i
    have h1 : x₁ ≤ st.stateUpper := by simpa [hi, Record.upperVal] using h
    exact (min_le_left x₁ _).trans h1

@[simp] lemma terminalVal_castK {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (st : GameState K₁) :
    terminalVal (st.castK hK) = terminalVal st := rfl

lemma terminalVal_shift {K : ℕ} (c : ℝ) (st : GameState K) :
    terminalVal (st.shift c) = terminalVal st + c := by
  have hlen : (st.shift c).recs.length = st.recs.length := st.shift_length c
  apply le_antisymm
  · rw [terminalVal_le_iff]
    constructor
    · intro i x s hi
      let i0 : Fin st.recs.length := i.cast hlen
      have hget : (st.shift c).recs[i] = (st.recs[i0]).shift c := st.shift_get c i
      rw [hget] at hi
      cases h0 : st.recs[i0] with
      | cloud x0 s0 =>
        rw [h0] at hi
        simp only [Record.shift, Record.cloud.injEq] at hi
        rcases hi with ⟨rfl, rfl⟩
        linarith [le_terminalVal_of_cloud st i0 h0]
      | atom x0 => rw [h0] at hi; simp [Record.shift] at hi
    · intro i j x₁ x₂ hne hi hj
      let i0 : Fin st.recs.length := i.cast hlen
      let j0 : Fin st.recs.length := j.cast hlen
      have hne0 : i0 ≠ j0 := fun heq => hne (fin_ext_val heq)
      have hgeti : (st.shift c).recs[i] = (st.recs[i0]).shift c := st.shift_get c i
      have hgetj : (st.shift c).recs[j] = (st.recs[j0]).shift c := st.shift_get c j
      rw [hgeti] at hi; rw [hgetj] at hj
      cases h1 : st.recs[i0] with
      | cloud _ _ => rw [h1] at hi; simp [Record.shift] at hi
      | atom a₁ =>
        rw [h1] at hi; simp only [Record.shift, Record.atom.injEq] at hi
        cases h2 : st.recs[j0] with
        | cloud _ _ => rw [h2] at hj; simp [Record.shift] at hj
        | atom a₂ =>
          rw [h2] at hj; simp only [Record.shift, Record.atom.injEq] at hj
          rcases hi with rfl; rcases hj with rfl
          have hm := le_terminalVal_of_atoms st hne0 h1 h2
          rw [min_add_add_right]; linarith
  · rw [← le_sub_iff_add_le]
    rw [terminalVal_le_iff]
    constructor
    · intro i x s hi
      let i' : Fin (st.shift c).recs.length := i.cast hlen.symm
      have hget : (st.shift c).recs[i'] = Record.cloud (x + c) s := by
        rw [st.shift_get c i']; change (st.recs[i]).shift c = _; rw [hi]; rfl
      linarith [le_terminalVal_of_cloud (st.shift c) i' hget]
    · intro i j x₁ x₂ hne hi hj
      let i' : Fin (st.shift c).recs.length := i.cast hlen.symm
      let j' : Fin (st.shift c).recs.length := j.cast hlen.symm
      have hne' : i' ≠ j' := fun heq => hne (fin_ext_val heq)
      have hgeti : (st.shift c).recs[i'] = Record.atom (x₁ + c) := by
        rw [st.shift_get c i']; change (st.recs[i]).shift c = _; rw [hi]; rfl
      have hgetj : (st.shift c).recs[j'] = Record.atom (x₂ + c) := by
        rw [st.shift_get c j']; change (st.recs[j]).shift c = _; rw [hj]; rfl
      have hm := le_terminalVal_of_atoms (st.shift c) hne' hgeti hgetj
      rw [min_add_add_right] at hm; linarith

lemma terminalVal_initState (K : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R) :
    terminalVal (initState K hK R hR) = R := by
  let z0 : Fin (initState K hK R hR).recs.length := ⟨0, by simp [initState]⟩
  have hget0 : (initState K hK R hR).recs[z0] = Record.cloud 0 R := rfl
  apply le_antisymm
  · rw [terminalVal_le_iff]
    constructor
    · intro i x s hi
      have h0 : i = z0 := Fin.ext (by have := i.2; simp [initState] at this; omega)
      subst h0
      rw [hget0, Record.cloud.injEq] at hi
      rcases hi with ⟨rfl, rfl⟩
      linarith
    · intro i _ _ _ _ hi _
      have h0 : i = z0 := Fin.ext (by have := i.2; simp [initState] at this; omega)
      subst h0
      rw [hget0] at hi; exact Record.noConfusion hi
  · have h := le_terminalVal_of_cloud (initState K hK R hR) z0 hget0
    linarith

lemma minScore_initState (K : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R) :
    (initState K hK R hR).minScore = 0 := by
  apply le_antisymm
  · exact (initState K hK R hR).minScore_le_score ⟨0, by simp [initState]⟩
  · rw [GameState.le_minScore_iff]
    intro i
    have h0 : i = ⟨0, by simp [initState]⟩ := Fin.ext (by have := i.2; simp [initState] at this; omega)
    subst h0
    simp [initState, Record.score]

lemma stateUpper_initState (K : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R) :
    (initState K hK R hR).stateUpper = R := by
  apply le_antisymm
  · rw [GameState.stateUpper_le_iff]
    intro i
    have h0 : i = ⟨0, by simp [initState]⟩ := Fin.ext (by have := i.2; simp [initState] at this; omega)
    subst h0
    simp [initState, Record.upperVal]
  · have h := (initState K hK R hR).upperVal_le_stateUpper ⟨0, by simp [initState]⟩
    simpa [initState, Record.upperVal] using h

/-! ### 2. Explicit Genealogy Moves: `ReorgMove`, `MinAssign`, `UpdateMove` -/

/-- Phase 1 (Max reorganization) with explicit parent pointers `parent`.
    Clouds copy an identical cloud; atoms either extract score `x` from a cloud `(x, s)`
    or preserve an existing atom `x` injectively. -/
structure ReorgMove (K : ℕ) (st : GameState K) where
  next : GameState K
  parent : Fin next.recs.length → Fin st.recs.length
  valid : ∀ j : Fin next.recs.length,
    match next.recs[j], st.recs[parent j] with
    | .cloud x' s', .cloud x s => x' = x ∧ s' = s
    | .atom x', .cloud x _ => x' = x
    | .atom x', .atom x => x' = x
    | .cloud _ _, .atom _ => False
  atom_inj : ∀ j₁ j₂ : Fin next.recs.length,
    (st.recs[parent j₁]).isCloud = false → parent j₁ = parent j₂ → j₁ = j₂

namespace ReorgMove

/-- Identity reorganization keeping `st` unchanged. -/
def id {K : ℕ} (st : GameState K) : ReorgMove K st where
  next := st
  parent := _root_.id
  valid j := by cases h : st.recs[j] <;> simp [h]
  atom_inj _ _ _ h := h

instance {K : ℕ} (st : GameState K) : Nonempty (ReorgMove K st) := ⟨ReorgMove.id st⟩

/-- Compose two reorganizations. -/
def comp {K : ℕ} {s₀ : GameState K} (m₁ : ReorgMove K s₀) (m₂ : ReorgMove K m₁.next) :
    ReorgMove K s₀ where
  next := m₂.next
  parent j := m₁.parent (m₂.parent j)
  valid j := by
    have hv1 := m₁.valid (m₂.parent j)
    have hv2 := m₂.valid j
    cases h2 : m₂.next.recs[j] <;> cases h1 : m₁.next.recs[m₂.parent j] <;>
      cases h0 : s₀.recs[m₁.parent (m₂.parent j)] <;>
      simp_all
  atom_inj j₁ j₂ hat heq := by
    have hp1_atom : (m₁.next.recs[m₂.parent j₁]).isCloud = false := by
      have hv1 := m₁.valid (m₂.parent j₁)
      cases h1 : m₁.next.recs[m₂.parent j₁] <;> cases h0 : s₀.recs[m₁.parent (m₂.parent j₁)] <;>
        simp_all [Record.isCloud]
    have hmid : m₂.parent j₁ = m₂.parent j₂ := m₁.atom_inj (m₂.parent j₁) (m₂.parent j₂) hat heq
    exact m₂.atom_inj j₁ j₂ hp1_atom hmid

/-- Lift a `ReorgMove K₁` to `ReorgMove K₂` for `K₁ ≤ K₂`. -/
def castK {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {st : GameState K₁} (m : ReorgMove K₁ st) :
    ReorgMove K₂ (st.castK hK) where
  next := m.next.castK hK
  parent := m.parent
  valid := m.valid
  atom_inj := m.atom_inj

/-- Shift a reorganization by constant `c`. -/
def shift {K : ℕ} (c : ℝ) {st : GameState K} (m : ReorgMove K st) :
    ReorgMove K (st.shift c) where
  next := m.next.shift c
  parent j := (m.parent (j.cast (m.next.shift_length c))).cast (st.shift_length c).symm
  valid j := by
    let j0 : Fin m.next.recs.length := j.cast (m.next.shift_length c)
    let p' : Fin (st.shift c).recs.length := (m.parent j0).cast (st.shift_length c).symm
    have hv := m.valid j0
    have h1 : (m.next.shift c).recs[j] = (m.next.recs[j0]).shift c := m.next.shift_get c j
    have h2 : (st.shift c).recs[p'] = (st.recs[m.parent j0]).shift c := st.shift_get c p'
    change match (m.next.shift c).recs[j], (st.shift c).recs[p'] with
      | .cloud x' s', .cloud x s => x' = x ∧ s' = s
      | .atom x', .cloud x _ => x' = x
      | .atom x', .atom x => x' = x
      | .cloud _ _, .atom _ => False
    rw [h1, h2]
    cases ha : m.next.recs[j0] <;> cases hb : st.recs[m.parent j0] <;>
      simp_all [Record.shift]
  atom_inj j₁ j₂ hat heq := by
    let i₁ : Fin m.next.recs.length := j₁.cast (m.next.shift_length c)
    let i₂ : Fin m.next.recs.length := j₂.cast (m.next.shift_length c)
    let p₁' : Fin (st.shift c).recs.length := (m.parent i₁).cast (st.shift_length c).symm
    have h2 : (st.shift c).recs[p₁'] = (st.recs[m.parent i₁]).shift c := st.shift_get c p₁'
    have hat0 : (st.recs[m.parent i₁]).isCloud = false := by
      have hat' : ((st.shift c).recs[p₁']).isCloud = false := hat
      rw [h2, Record.isCloud_shift] at hat'
      exact hat'
    have heq0 : m.parent i₁ = m.parent i₂ := fin_ext_val heq
    exact fin_ext_val (m.atom_inj i₁ i₂ hat0 heq0)

lemma minScore_le {K : ℕ} {st : GameState K} (m : ReorgMove K st) :
    st.minScore ≤ m.next.minScore := by
  rw [GameState.le_minScore_iff]
  intro j
  have hv := m.valid j
  have hms := st.minScore_le_score (m.parent j)
  cases h1 : m.next.recs[j] <;> cases h0 : st.recs[m.parent j] <;>
    simp_all [Record.score]

lemma stateUpper_le {K : ℕ} {st : GameState K} (m : ReorgMove K st) :
    m.next.stateUpper ≤ st.stateUpper := by
  rw [GameState.stateUpper_le_iff]
  intro j
  have hv := m.valid j
  have hu := st.upperVal_le_stateUpper (m.parent j)
  cases h1 : m.next.recs[j] with
  | cloud x' s' =>
    cases h0 : st.recs[m.parent j] with
    | cloud x s =>
      simp only [h1, h0] at hv
      rcases hv with ⟨rfl, rfl⟩
      simpa [h0, Record.upperVal] using hu
    | atom _ => simp [h1, h0] at hv
  | atom x' =>
    cases h0 : st.recs[m.parent j] with
    | cloud x s =>
      simp only [h1, h0] at hv
      subst hv
      have hs := st.rate_nonneg_of_get (m.parent j) h0
      simp only [h0, Record.upperVal] at hu
      dsimp [Record.upperVal]; linarith
    | atom x =>
      simp only [h1, h0] at hv
      subst hv
      simpa [h0, Record.upperVal] using hu

end ReorgMove

/-- Phase 2 (Min assignment): assigns an input simplex `cloudDist i` to each cloud
    and a pure input `atomInput i` to each atom. -/
structure MinAssign (X : Type*) [Fintype X] {K : ℕ} (st : GameState K) where
  cloudDist : Fin st.recs.length → Simplex X
  atomInput : Fin st.recs.length → X

namespace MinAssign

/-- Constant pure assignment `a₀` on every record (proves `gameVal ≤ stateUpper`). -/
noncomputable def const {X : Type*} [Fintype X] [DecidableEq X] {K : ℕ}
    (a₀ : X) (st : GameState K) : MinAssign X st where
  cloudDist _ := Simplex.pure a₀
  atomInput _ := a₀

noncomputable instance {X : Type*} [Fintype X] [Nonempty X] {K : ℕ} (st : GameState K) :
    Nonempty (MinAssign X st) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨⟨fun _ => Simplex.uniform, fun _ => x₀⟩⟩

/-- Transport a `MinAssign` across two states of identical list length. -/
def castLen {X : Type*} [Fintype X] {K₁ K₂ : ℕ} {s₁ : GameState K₁} {s₂ : GameState K₂}
    (hlen : s₁.recs.length = s₂.recs.length) (a : MinAssign X s₁) : MinAssign X s₂ where
  cloudDist i := a.cloudDist (i.cast hlen.symm)
  atomInput i := a.atomInput (i.cast hlen.symm)

def castK {X : Type*} [Fintype X] {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {st : GameState K₁}
    (a : MinAssign X st) : MinAssign X (st.castK hK) where
  cloudDist := a.cloudDist
  atomInput := a.atomInput

def uncastK {X : Type*} [Fintype X] {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {st : GameState K₁}
    (a : MinAssign X (st.castK hK)) : MinAssign X st where
  cloudDist := a.cloudDist
  atomInput := a.atomInput

def shift {X : Type*} [Fintype X] {K : ℕ} (c : ℝ) {st : GameState K}
    (a : MinAssign X st) : MinAssign X (st.shift c) where
  cloudDist i := a.cloudDist (i.cast (st.shift_length c))
  atomInput i := a.atomInput (i.cast (st.shift_length c))

def unshift {X : Type*} [Fintype X] {K : ℕ} (c : ℝ) {st : GameState K}
    (a : MinAssign X (st.shift c)) : MinAssign X st where
  cloudDist i := a.cloudDist (i.cast (st.shift_length c).symm)
  atomInput i := a.atomInput (i.cast (st.shift_length c).symm)

lemma shift_unshift {X : Type*} [Fintype X] {K : ℕ} (c : ℝ) {st : GameState K}
    (a : MinAssign X (st.shift c)) : (a.unshift c).shift c = a := by
  cases a; rfl

end MinAssign

/-- Phase 3 (Max update) with explicit output simplex `Q`, parent genealogy `parent`,
    and per-cloud spend rate `spend`. -/
structure UpdateMove {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (K : ℕ) (h : ℝ) (st : GameState K) (assign : MinAssign X st) where
  Q : Simplex Y
  next : GameState K
  parent : Fin next.recs.length → Fin st.recs.length
  spend : Fin next.recs.length → ℝ
  valid : ∀ j : Fin next.recs.length,
    match next.recs[j], st.recs[parent j] with
    | .cloud x' s', .cloud x s =>
        0 ≤ spend j ∧ spend j ≤ W.L ∧ h * spend j ≤ s ∧
        x' = x + h * F_gain W (assign.cloudDist (parent j)) Q (spend j) ∧
        s' = s - h * spend j
    | .atom x', .atom x =>
        x' = x + h * ∑ y : Y, Q y * Real.log (W.prob (assign.atomInput (parent j)) y)
    | _, _ => False
  atom_inj : ∀ j₁ j₂ : Fin next.recs.length,
    (st.recs[parent j₁]).isCloud = false → parent j₁ = parent j₂ → j₁ = j₂

namespace UpdateMove

lemma spend_le_div {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} {h : ℝ} {st : GameState K} {assign : MinAssign X st}
    (u : UpdateMove W K h st assign) (hh : 0 < h) (j : Fin u.next.recs.length)
    {x' s' x s : ℝ} (h1 : u.next.recs[j] = Record.cloud x' s')
    (h0 : st.recs[u.parent j] = Record.cloud x s) :
    0 ≤ u.spend j ∧ u.spend j ≤ min W.L (s / h) := by
  have hv := u.valid j
  simp only [h1, h0] at hv
  exact ⟨hv.1, le_min hv.2.1 ((le_div_iff₀ hh).mpr (by linarith [hv.2.2.1]))⟩

/-- Canonical zero-spend update keeping all records with any output distribution `Q`. -/
noncomputable def stayZero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {K : ℕ} (h : ℝ) (st : GameState K) (assign : MinAssign X st) (Q : Simplex Y) :
    UpdateMove W K h st assign :=
  let nextRecs : List Record :=
    List.ofFn (fun i : Fin st.recs.length =>
      match st.recs[i] with
      | .cloud x s => Record.cloud (x + h * F_gain W (assign.cloudDist i) Q 0) s
      | .atom x => Record.atom (x + h * ∑ y : Y, Q y * Real.log (W.prob (assign.atomInput i) y)))
  let nextSt : GameState K :=
    { recs := nextRecs
      len_pos := by simpa [nextRecs] using st.len_pos
      len_le := by simpa [nextRecs] using st.len_le
      has_cloud := by
        obtain ⟨i, hi⟩ := st.exists_cloud_idx
        cases hget : st.recs[i] with
        | cloud x s =>
          refine ⟨Record.cloud (x + h * F_gain W (assign.cloudDist i) Q 0) s, ?_, rfl⟩
          rw [List.mem_ofFn]
          exact ⟨i, by simp [hget]⟩
        | atom _ => simp [hget, Record.isCloud] at hi
      rate_nonneg := by
        intro x' s' hmem
        rw [List.mem_ofFn] at hmem
        obtain ⟨i, hi⟩ := hmem
        cases hget : st.recs[i] with
        | cloud x s =>
          simp only [hget, Record.cloud.injEq] at hi
          rcases hi with ⟨_, rfl⟩
          exact st.rate_nonneg_of_get i hget
        | atom _ => simp [hget] at hi }
  { Q := Q
    next := nextSt
    parent := fun j => ⟨j.1, by have := j.2; simp [nextSt, nextRecs] at this; exact this⟩
    spend := fun _ => 0
    valid := fun j => by
      let i : Fin st.recs.length := ⟨j.1, by have := j.2; simp [nextSt, nextRecs] at this; exact this⟩
      have hget : nextSt.recs[j] =
          match st.recs[i] with
          | .cloud x s => Record.cloud (x + h * F_gain W (assign.cloudDist i) Q 0) s
          | .atom x => Record.atom (x + h * ∑ y : Y, Q y * Real.log (W.prob (assign.atomInput i) y)) := by
        simp [nextSt, nextRecs, i]
      change match nextSt.recs[j], st.recs[i] with
        | .cloud x' s', .cloud x s =>
            0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ W.L ∧ h * 0 ≤ s ∧
            x' = x + h * F_gain W (assign.cloudDist i) Q 0 ∧ s' = s - h * 0
        | .atom x', .atom x =>
            x' = x + h * ∑ y : Y, Q y * Real.log (W.prob (assign.atomInput i) y)
        | _, _ => False
      rw [hget]
      cases h0 : st.recs[i] with
      | cloud x s =>
        exact ⟨le_rfl, W.L_nonneg, by simpa using st.rate_nonneg_of_get i h0, rfl, by ring⟩
      | atom x => rfl
    atom_inj := fun _ _ _ heq => fin_ext_val heq }

noncomputable instance {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {K : ℕ} {h : ℝ} {st : GameState K} {assign : MinAssign X st} :
    Nonempty (UpdateMove W K h st assign) :=
  ⟨UpdateMove.stayZero W h st assign Simplex.uniform⟩

/-- Lift an `UpdateMove` from capacity `K₁` to `K₂` (`K₁ ≤ K₂`). -/
def castK {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {h : ℝ} {st : GameState K₁}
    {assign : MinAssign X st} (u : UpdateMove W K₁ h st assign) :
    UpdateMove W K₂ h (st.castK hK) (assign.castK hK) where
  Q := u.Q
  next := u.next.castK hK
  parent := u.parent
  spend := u.spend
  valid := u.valid
  atom_inj := u.atom_inj

/-- Shift an `UpdateMove` from `st` with `assign2.unshift c` to `st.shift c` with `assign2`. -/
def shiftTo {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} (c : ℝ) {h : ℝ} {st : GameState K}
    {assign2 : MinAssign X (st.shift c)} (u : UpdateMove W K h st (assign2.unshift c)) :
    UpdateMove W K h (st.shift c) assign2 where
  Q := u.Q
  next := u.next.shift c
  parent j := (u.parent (j.cast (u.next.shift_length c))).cast (st.shift_length c).symm
  spend j := u.spend (j.cast (u.next.shift_length c))
  valid j := by
    let j0 : Fin u.next.recs.length := j.cast (u.next.shift_length c)
    let p' : Fin (st.shift c).recs.length := (u.parent j0).cast (st.shift_length c).symm
    have hv := u.valid j0
    have h1 : (u.next.shift c).recs[j] = (u.next.recs[j0]).shift c := u.next.shift_get c j
    have h2 : (st.shift c).recs[p'] = (st.recs[u.parent j0]).shift c := st.shift_get c p'
    change match (u.next.shift c).recs[j], (st.shift c).recs[p'] with
      | .cloud x' s', .cloud x s =>
          0 ≤ u.spend j0 ∧ u.spend j0 ≤ W.L ∧ h * u.spend j0 ≤ s ∧
          x' = x + h * F_gain W (assign2.cloudDist p') u.Q (u.spend j0) ∧
          s' = s - h * u.spend j0
      | .atom x', .atom x =>
          x' = x + h * ∑ y : Y, u.Q y * Real.log (W.prob (assign2.atomInput p') y)
      | _, _ => False
    rw [h1, h2]
    cases ha : u.next.recs[j0] <;> cases hb : st.recs[u.parent j0] <;>
      simp only [ha, hb, Record.shift] at hv ⊢
    · rcases hv with ⟨hsp0, hspL, hhs, hx, hs⟩
      refine ⟨hsp0, hspL, hhs, ?_, hs⟩
      have hcd : (assign2.unshift c).cloudDist (u.parent j0) = assign2.cloudDist p' := rfl
      rw [hcd] at hx; rw [hx]; ring
    · have hai : (assign2.unshift c).atomInput (u.parent j0) = assign2.atomInput p' := rfl
      rw [hai] at hv; rw [hv]; ring
  atom_inj j₁ j₂ hat heq := by
    let i₁ : Fin u.next.recs.length := j₁.cast (u.next.shift_length c)
    let i₂ : Fin u.next.recs.length := j₂.cast (u.next.shift_length c)
    let p₁' : Fin (st.shift c).recs.length := (u.parent i₁).cast (st.shift_length c).symm
    have h2 : (st.shift c).recs[p₁'] = (st.recs[u.parent i₁]).shift c := st.shift_get c p₁'
    have hat0 : (st.recs[u.parent i₁]).isCloud = false := by
      have hat' : ((st.shift c).recs[p₁']).isCloud = false := hat
      rw [h2, Record.isCloud_shift] at hat'
      exact hat'
    have heq0 : u.parent i₁ = u.parent i₂ := fin_ext_val heq
    exact fin_ext_val (u.atom_inj i₁ i₂ hat0 heq0)

lemma minScore_ge {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} (hpos : W.IsStrictlyPositive) {K : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {st : GameState K} {assign : MinAssign X st} (u : UpdateMove W K h st assign) :
    st.minScore - h * W.L ≤ u.next.minScore := by
  rw [GameState.le_minScore_iff]
  intro j
  have hv := u.valid j
  have hms := st.minScore_le_score (u.parent j)
  cases h1 : u.next.recs[j] with
  | cloud x' s' =>
    cases h0 : st.recs[u.parent j] with
    | cloud x s =>
      simp only [h1, h0] at hv
      have hF := (F_gain_bounds W hpos (assign.cloudDist (u.parent j)) u.Q hv.1).1
      rw [h0] at hms; dsimp [Record.score] at hms ⊢
      nlinarith [hv.2.2.2.1]
    | atom _ => simp [h1, h0] at hv
  | atom x' =>
    cases h0 : st.recs[u.parent j] with
    | cloud _ _ => simp [h1, h0] at hv
    | atom x =>
      simp only [h1, h0] at hv
      have hlog : -W.L ≤ ∑ y : Y, u.Q y * Real.log (W.prob (assign.atomInput (u.parent j)) y) := by
        calc -W.L = ∑ y : Y, u.Q y * (-W.L) := by rw [← Finset.sum_mul, u.Q.sum_eq_one, one_mul]
          _ ≤ ∑ y : Y, u.Q y * Real.log (W.prob (assign.atomInput (u.parent j)) y) :=
              Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (W.neg_L_le_log (hpos _ y)) (u.Q.nonneg y))
      rw [h0] at hms; dsimp [Record.score] at hms ⊢
      nlinarith

lemma stateUpper_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} (hpos : W.IsStrictlyPositive) {K : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {st : GameState K} {assign : MinAssign X st} (u : UpdateMove W K h st assign) :
    u.next.stateUpper ≤ st.stateUpper := by
  rw [GameState.stateUpper_le_iff]
  intro j
  have hv := u.valid j
  have hu := st.upperVal_le_stateUpper (u.parent j)
  cases h1 : u.next.recs[j] with
  | cloud x' s' =>
    cases h0 : st.recs[u.parent j] with
    | cloud x s =>
      simp only [h1, h0] at hv
      have hF := (F_gain_bounds W hpos (assign.cloudDist (u.parent j)) u.Q hv.1).2
      rw [h0] at hu; dsimp [Record.upperVal] at hu ⊢
      nlinarith [hv.1, hv.2.2.2.1, hv.2.2.2.2]
    | atom _ => simp [h1, h0] at hv
  | atom x' =>
    cases h0 : st.recs[u.parent j] with
    | cloud _ _ => simp [h1, h0] at hv
    | atom x =>
      simp only [h1, h0] at hv
      have hlog : ∑ y : Y, u.Q y * Real.log (W.prob (assign.atomInput (u.parent j)) y) ≤ 0 :=
        Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (u.Q.nonneg y) (W.log_prob_le_zero _ y))
      rw [h0] at hu; dsimp [Record.upperVal] at hu ⊢
      nlinarith

/-- Under constant pure input `a₀`, `h * H(Q) + stateUpper upd.next ≤ stateUpper st` by Gibbs' inequality! -/
lemma entropy_add_stateUpper_le_of_const {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y]
    {W : DMC X Y} (hpos : W.IsStrictlyPositive) {K : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {st : GameState K} (a₀ : X) (u : UpdateMove W K h st (MinAssign.const a₀ st)) :
    h * entropy u.Q + u.next.stateUpper ≤ st.stateUpper := by
  have hkl : 0 ≤ klDiv u.Q (W.prob a₀) :=
    klDiv_nonneg u.Q (fun y => W.nonneg a₀ y) (fun y _ => hpos a₀ y) (le_of_eq (W.row_sum a₀))
  have hgibbs : entropy u.Q + ∑ y : Y, u.Q y * Real.log (W.prob a₀ y) ≤ 0 := by
    rw [klDiv_eq_sub_entropy u.Q (fun y => hpos a₀ y)] at hkl
    linarith
  rw [← le_sub_iff_add_le', GameState.stateUpper_le_iff]
  intro j
  have hv := u.valid j
  have hu := st.upperVal_le_stateUpper (u.parent j)
  cases h1 : u.next.recs[j] with
  | cloud x' s' =>
    cases h0 : st.recs[u.parent j] with
    | cloud x s =>
      simp only [h1, h0, MinAssign.const] at hv
      have htest := F_gain_test W hpos (Simplex.pure a₀) u.Q le_rfl hv.1
      rw [f_price_pure W hpos a₀ u.Q one_ne_zero] at htest
      rw [h0] at hu; dsimp [Record.upperVal] at hu ⊢
      nlinarith [hv.2.2.2.1, hv.2.2.2.2]
    | atom _ => simp [h1, h0] at hv
  | atom x' =>
    cases h0 : st.recs[u.parent j] with
    | cloud _ _ => simp [h1, h0] at hv
    | atom x =>
      simp only [h1, h0, MinAssign.const] at hv
      rw [h0] at hu; dsimp [Record.upperVal] at hu ⊢
      nlinarith

end UpdateMove

/-! ### 3. Game Value Recursion, Uniform Bounds, Monotonicity, and Shift Equivariance -/

/-- Single-step minimax value operator of the Record Game. -/
noncomputable def stepVal {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (K : ℕ) (h : ℝ) (V : GameState K → ℝ) (st : GameState K) : ℝ :=
  ⨆ (reorg : ReorgMove K st),
    ⨅ (assign : MinAssign X reorg.next),
      ⨆ (upd : UpdateMove W K h reorg.next assign),
        h * entropy upd.Q + V upd.next

/-- Multi-step Record Game value on an arbitrary step-length list `hs : List ℝ`. -/
noncomputable def gameVal {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (K : ℕ) : List ℝ → GameState K → ℝ
  | [], st => terminalVal st
  | h :: hs, st => stepVal W K h (gameVal W K hs) st

/-- Uniform `D`-step game value `V_{K, D}(W, R)`. -/
noncomputable def V_KD {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (K D : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R) : ℝ :=
  gameVal W K (List.replicate D (1 / (D : ℝ))) (initState K hK R hR)

/-- Fixed-capacity inner mesh limit `v_K(W, R) = inf_{d ≥ 0} (V_{K, d+1}(W, R) + L / (d + 1))`. -/
noncomputable def v_K {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (K : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R) : ℝ :=
  ⨅ (d : ℕ), (V_KD W K (d + 1) hK R hR + W.L / ((d : ℝ) + 1))

/-- Full-rate reliability formula `E_game W R = R - sup_{K ≥ 1} v_K(W, R)`. -/
noncomputable def E_game {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (R : ℝ) (hR : 0 ≤ R) : ℝ :=
  R - ⨆ (k : ℕ), v_K W (k + 1) (Nat.succ_pos k) R hR

/-- Uniform boundedness helper for `stepVal` given lower/upper bounds on `V` on reachable states. -/
lemma stepVal_bdd_aux {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} (hpos : W.IsStrictlyPositive) {K : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {V : GameState K → ℝ} {st : GameState K} {lo hi : ℝ}
    (hV : ∀ st' : GameState K, st.minScore - h * W.L ≤ st'.minScore → st'.stateUpper ≤ st.stateUpper →
      lo ≤ V st' ∧ V st' ≤ hi) :
    (∀ (reorg : ReorgMove K st) (assign : MinAssign X reorg.next),
      BddAbove (Set.range (fun upd : UpdateMove W K h reorg.next assign =>
        h * entropy upd.Q + V upd.next))) ∧
    (∀ (reorg : ReorgMove K st),
      BddBelow (Set.range (fun assign : MinAssign X reorg.next =>
        ⨆ upd : UpdateMove W K h reorg.next assign, h * entropy upd.Q + V upd.next))) ∧
    BddAbove (Set.range (fun reorg : ReorgMove K st =>
      ⨅ assign : MinAssign X reorg.next,
        ⨆ upd : UpdateMove W K h reorg.next assign, h * entropy upd.Q + V upd.next)) := by
  have hreach : ∀ (reorg : ReorgMove K st) (assign : MinAssign X reorg.next)
      (upd : UpdateMove W K h reorg.next assign),
      lo ≤ h * entropy upd.Q + V upd.next ∧
      h * entropy upd.Q + V upd.next ≤ hi + h * Real.log (Fintype.card Y : ℝ) := by
    intro reorg assign upd
    have hmin : st.minScore - h * W.L ≤ upd.next.minScore :=
      le_trans (sub_le_sub_right reorg.minScore_le _) (upd.minScore_ge hpos hh)
    have hmax : upd.next.stateUpper ≤ st.stateUpper :=
      (upd.stateUpper_le hpos hh).trans reorg.stateUpper_le
    have hvb := hV upd.next hmin hmax
    have he0 : 0 ≤ entropy upd.Q := entropy_nonneg upd.Q
    have he1 : entropy upd.Q ≤ Real.log (Fintype.card Y : ℝ) := entropy_le_log_card upd.Q
    constructor <;> nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro reorg assign
    refine ⟨hi + h * Real.log (Fintype.card Y : ℝ), ?_⟩
    rintro _ ⟨upd, rfl⟩
    exact (hreach reorg assign upd).2
  · intro reorg
    refine ⟨lo, ?_⟩
    rintro _ ⟨assign, rfl⟩
    have hbd : BddAbove (Set.range (fun upd : UpdateMove W K h reorg.next assign =>
        h * entropy upd.Q + V upd.next)) := ⟨hi + h * Real.log (Fintype.card Y : ℝ),
      by rintro _ ⟨u, rfl⟩; exact (hreach reorg assign u).2⟩
    let u0 : UpdateMove W K h reorg.next assign := UpdateMove.stayZero W h reorg.next assign Simplex.uniform
    exact (hreach reorg assign u0).1.trans (le_ciSup hbd u0)
  · refine ⟨hi + h * Real.log (Fintype.card Y : ℝ), ?_⟩
    rintro _ ⟨reorg, rfl⟩
    have hbd_lo : BddBelow (Set.range (fun assign : MinAssign X reorg.next =>
        ⨆ upd : UpdateMove W K h reorg.next assign, h * entropy upd.Q + V upd.next)) := by
      refine ⟨lo, ?_⟩
      rintro _ ⟨assign, rfl⟩
      have hbd : BddAbove (Set.range (fun upd : UpdateMove W K h reorg.next assign =>
          h * entropy upd.Q + V upd.next)) := ⟨hi + h * Real.log (Fintype.card Y : ℝ),
        by rintro _ ⟨u, rfl⟩; exact (hreach reorg assign u).2⟩
      let u0 : UpdateMove W K h reorg.next assign := UpdateMove.stayZero W h reorg.next assign Simplex.uniform
      exact (hreach reorg assign u0).1.trans (le_ciSup hbd u0)
    obtain ⟨a0⟩ := (inferInstance : Nonempty (MinAssign X reorg.next))
    refine (ciInf_le hbd_lo a0).trans ?_
    exact ciSup_le (fun upd => (hreach reorg a0 upd).2)

/-- Uniform tight bounds on `gameVal`: `minScore st - hs.sum * W.L ≤ gameVal W K hs st ≤ stateUpper st`. -/
theorem gameVal_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) :
    ∀ (hs : List ℝ), (∀ h ∈ hs, 0 ≤ h) → ∀ (st : GameState K),
      st.minScore - hs.sum * W.L ≤ gameVal W K hs st ∧ gameVal W K hs st ≤ st.stateUpper
  | [], _, st => by
    simp only [gameVal, List.sum_nil, zero_mul, sub_zero]
    exact ⟨minScore_le_terminalVal st, terminalVal_le_stateUpper st⟩
  | h :: hs, hnn, st => by
    classical
    have hh : 0 ≤ h := hnn h List.mem_cons_self
    have hhs : ∀ r ∈ hs, 0 ≤ r := fun r hr => hnn r (List.mem_cons_of_mem h hr)
    have ih := gameVal_bounds W hpos K hs hhs
    have hbdd := stepVal_bdd_aux hpos hh (V := gameVal W K hs) (st := st)
      (lo := st.minScore - (h + hs.sum) * W.L) (hi := st.stateUpper) (fun st' hmin hmax =>
        ⟨by linarith [(ih st').1], (ih st').2.trans hmax⟩)
    unfold gameVal stepVal
    constructor
    · refine le_trans ?_ (le_ciSup hbdd.2.2 (ReorgMove.id st))
      apply le_ciInf
      intro assign
      let u0 := UpdateMove.stayZero W h (ReorgMove.id st).next assign Simplex.uniform
      refine le_trans ?_ (le_ciSup (hbdd.1 (ReorgMove.id st) assign) u0)
      have he0 : 0 ≤ entropy u0.Q := entropy_nonneg u0.Q
      have hmin : st.minScore - h * W.L ≤ u0.next.minScore := u0.minScore_ge hpos hh
      have hih := (ih u0.next).1
      simp only [List.sum_cons]
      nlinarith
    · apply ciSup_le
      intro reorg
      obtain ⟨x₀⟩ := ‹Nonempty X›
      let a0 : MinAssign X reorg.next := MinAssign.const x₀ reorg.next
      refine (ciInf_le (hbdd.2.1 reorg) a0).trans ?_
      apply ciSup_le
      intro upd
      have h1 := (ih upd.next).2
      have h2 := upd.entropy_add_stateUpper_le_of_const hpos hh x₀
      have h3 := reorg.stateUpper_le
      linarith

/-- Convenient `stepVal` boundedness specialization for `gameVal W K hs`. -/
lemma gameVal_step_bdd {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ)
    {h : ℝ} (hh : 0 ≤ h) {hs : List ℝ} (hhs : ∀ r ∈ hs, 0 ≤ r) (st : GameState K) :
    (∀ (reorg : ReorgMove K st) (assign : MinAssign X reorg.next),
      BddAbove (Set.range (fun upd : UpdateMove W K h reorg.next assign =>
        h * entropy upd.Q + gameVal W K hs upd.next))) ∧
    (∀ (reorg : ReorgMove K st),
      BddBelow (Set.range (fun assign : MinAssign X reorg.next =>
        ⨆ upd : UpdateMove W K h reorg.next assign, h * entropy upd.Q + gameVal W K hs upd.next))) ∧
    BddAbove (Set.range (fun reorg : ReorgMove K st =>
      ⨅ assign : MinAssign X reorg.next,
        ⨆ upd : UpdateMove W K h reorg.next assign, h * entropy upd.Q + gameVal W K hs upd.next)) :=
  stepVal_bdd_aux hpos hh (V := gameVal W K hs) (st := st)
    (lo := st.minScore - (h + hs.sum) * W.L) (hi := st.stateUpper) (fun st' hmin hmax =>
      ⟨by linarith [(gameVal_bounds W hpos K hs hhs st').1],
       (gameVal_bounds W hpos K hs hhs st').2.trans hmax⟩)

lemma replicate_nonneg (D : ℕ) : ∀ h ∈ List.replicate D ((1 : ℝ) / (D : ℝ)), 0 ≤ h := by
  intro h hh
  rw [List.mem_replicate] at hh
  rw [hh.2]
  positivity

lemma replicate_sum_le_one (D : ℕ) : (List.replicate D ((1 : ℝ) / (D : ℝ))).sum ≤ 1 := by
  rw [List.sum_replicate, nsmul_eq_mul]
  by_cases hD : D = 0
  · subst hD; norm_num
  · have hDp : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD
    rw [mul_one_div_cancel hDp]

/-- Tight bounds `-W.L ≤ V_KD W K D hK R hR ≤ R` for all `D : ℕ`. -/
theorem V_KD_bounds_tight {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K D : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R) :
    -W.L ≤ V_KD W K D hK R hR ∧ V_KD W K D hK R hR ≤ R := by
  unfold V_KD
  have hbd := gameVal_bounds W hpos K (List.replicate D (1 / (D : ℝ)))
    (replicate_nonneg D) (initState K hK R hR)
  rw [minScore_initState, stateUpper_initState] at hbd
  have hsum := replicate_sum_le_one D
  exact ⟨by nlinarith [W.L_nonneg, hbd.1], hbd.2⟩

/-- Bounds `-W.L ≤ V_KD W K D hK R hR ≤ R + ln |Y|`. -/
theorem V_KD_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K D : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R) :
    -W.L ≤ V_KD W K D hK R hR ∧ V_KD W K D hK R hR ≤ R + Real.log (Fintype.card Y : ℝ) := by
  have h := V_KD_bounds_tight W hpos K D hK R hR
  have hlog : 0 ≤ Real.log (Fintype.card Y : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  exact ⟨h.1, by linarith [h.2]⟩

/-- Score-shift equivariance of `gameVal`. -/
lemma gameVal_shift {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (c : ℝ) :
    ∀ (hs : List ℝ), (∀ h ∈ hs, 0 ≤ h) → ∀ (st : GameState K),
      gameVal W K hs (st.shift c) = gameVal W K hs st + c
  | [], _, st => terminalVal_shift c st
  | h :: hs, hnn, st => by
    have hh : 0 ≤ h := hnn h List.mem_cons_self
    have hhs : ∀ r ∈ hs, 0 ≤ r := fun r hr => hnn r (List.mem_cons_of_mem h hr)
    have ih := gameVal_shift W hpos K c hs hhs
    have hone : ∀ (c' : ℝ) (st' : GameState K),
        gameVal W K (h :: hs) st' + c' ≤ gameVal W K (h :: hs) (st'.shift c') := by
      intro c' st'
      have ih' := gameVal_shift W hpos K c' hs hhs
      have hbdd1 := gameVal_step_bdd W hpos K hh hhs st'
      have hbdd2 := gameVal_step_bdd W hpos K hh hhs (st'.shift c')
      unfold gameVal stepVal
      rw [← le_sub_iff_add_le]
      apply ciSup_le
      intro reorg1
      have hle_sup : (⨅ assign2 : MinAssign X (reorg1.shift c').next,
            ⨆ upd2 : UpdateMove W K h (reorg1.shift c').next assign2,
              h * entropy upd2.Q + gameVal W K hs upd2.next) ≤
          ⨆ reorg2 : ReorgMove K (st'.shift c'),
            ⨅ assign2 : MinAssign X reorg2.next,
              ⨆ upd2 : UpdateMove W K h reorg2.next assign2,
                h * entropy upd2.Q + gameVal W K hs upd2.next :=
        le_ciSup hbdd2.2.2 (reorg1.shift c')
      rw [le_sub_iff_add_le]
      refine le_trans ?_ hle_sup
      apply le_ciInf
      intro assign2
      let assign1 : MinAssign X reorg1.next := assign2.unshift c'
      refine (add_le_add (ciInf_le (hbdd1.2.1 reorg1) assign1) le_rfl).trans ?_
      rw [← le_sub_iff_add_le]
      apply ciSup_le
      intro upd1
      let upd2 : UpdateMove W K h (reorg1.shift c').next assign2 := upd1.shiftTo c'
      have hle2 := le_ciSup (hbdd2.1 (reorg1.shift c') assign2) upd2
      change h * entropy upd1.Q + gameVal W K hs (upd1.next.shift c') ≤ _ at hle2
      rw [ih' upd1.next] at hle2
      linarith
    apply le_antisymm
    · have hback := hone (-c) (st.shift c)
      have hcancel : (st.shift c).shift (-c) = st := by
        cases st with | mk recs lp ll hc rn =>
        simp only [GameState.shift, List.map_map, GameState.mk.injEq]
        conv_rhs => rw [← List.map_id recs]
        apply List.map_congr_left
        intro r _
        cases r <;> simp [Record.shift]
      rw [hcancel] at hback
      linarith
    · exact hone c st

/-- Monotonicity of `gameVal` in capacity `K`. -/
lemma gameVal_mono_K {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    ∀ (hs : List ℝ), (∀ h ∈ hs, 0 ≤ h) → ∀ (st : GameState K₁),
      gameVal W K₁ hs st ≤ gameVal W K₂ hs (st.castK hK)
  | [], _, st => le_of_eq (terminalVal_castK hK st).symm
  | h :: hs, hnn, st => by
    have hh : 0 ≤ h := hnn h List.mem_cons_self
    have hhs : ∀ r ∈ hs, 0 ≤ r := fun r hr => hnn r (List.mem_cons_of_mem h hr)
    have ih := gameVal_mono_K W hpos hK hs hhs
    have hbdd1 := gameVal_step_bdd W hpos K₁ hh hhs st
    have hbdd2 := gameVal_step_bdd W hpos K₂ hh hhs (st.castK hK)
    unfold gameVal stepVal
    apply ciSup_le
    intro reorg1
    refine le_trans ?_ (le_ciSup hbdd2.2.2 (reorg1.castK hK))
    apply le_ciInf
    intro assign2
    let assign1 : MinAssign X reorg1.next := assign2.uncastK hK
    refine (ciInf_le (hbdd1.2.1 reorg1) assign1).trans ?_
    apply ciSup_le
    intro upd1
    let upd2 : UpdateMove W K₂ h (reorg1.castK hK).next assign2 := upd1.castK hK
    have hle := le_ciSup (hbdd2.1 (reorg1.castK hK) assign2) upd2
    exact (add_le_add le_rfl (ih upd1.next)).trans hle

/-- Capacity monotonicity: `K₁ ≤ K₂ → V_KD W K₁ D R ≤ V_KD W K₂ D R`. -/
theorem V_KD_mono_K {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hle : K₁ ≤ K₂)
    (D : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    V_KD W K₁ D hK₁ R hR ≤ V_KD W K₂ D (hK₁.trans hle) R hR :=
  gameVal_mono_K W hpos hle (List.replicate D (1 / (D : ℝ))) (replicate_nonneg D)
    (initState K₁ hK₁ R hR)

/-! ### 4. Adaptive Strategies (`MaxStrategy`, `MinStrategy`), Traces, and Minimax Certification -/

/-- Deterministic (possibly adaptive / history-dependent) Max strategy for step list `hs` from `st`. -/
inductive MaxStrategy {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (K : ℕ) : List ℝ → GameState K → Type _
  | nil {st : GameState K} : MaxStrategy W K [] st
  | cons {h : ℝ} {hs : List ℝ} {st : GameState K}
      (reorg : ReorgMove K st)
      (upd : (assign : MinAssign X reorg.next) → UpdateMove W K h reorg.next assign)
      (next : (assign : MinAssign X reorg.next) → MaxStrategy W K hs (upd assign).next) :
      MaxStrategy W K (h :: hs) st

/-- Deterministic adaptive Min strategy for step list `hs` from `st`. -/
inductive MinStrategy {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (K : ℕ) : List ℝ → GameState K → Type _
  | nil {st : GameState K} : MinStrategy W K [] st
  | cons {h : ℝ} {hs : List ℝ} {st : GameState K}
      (assign : (reorg : ReorgMove K st) → MinAssign X reorg.next)
      (next : (reorg : ReorgMove K st) → (upd : UpdateMove W K h reorg.next (assign reorg)) →
        MinStrategy W K hs upd.next) :
      MinStrategy W K (h :: hs) st

/-- Explicit realized genealogy trace produced by playing `MaxStrategy` against `MinStrategy`. -/
inductive GameTrace {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (K : ℕ) : List ℝ → GameState K → Type _
  | nil {st : GameState K} : GameTrace W K [] st
  | cons {h : ℝ} {hs : List ℝ} {st : GameState K}
      (reorg : ReorgMove K st)
      (assign : MinAssign X reorg.next)
      (upd : UpdateMove W K h reorg.next assign)
      (rest : GameTrace W K hs upd.next) :
      GameTrace W K (h :: hs) st

/-- Realized trace of a `MaxStrategy` against a `MinStrategy`. -/
def playGame {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} :
    ∀ {hs : List ℝ} {st : GameState K},
      MaxStrategy W K hs st → MinStrategy W K hs st → GameTrace W K hs st
  | [], _, .nil, .nil => .nil
  | _ :: _, _, .cons reorg upd nextMax, .cons assign nextMin =>
    let a := assign reorg
    let u := upd a
    .cons reorg a u (playGame (nextMax a) (nextMin reorg u))

/-- Total payoff `∑ h_t H(Q_t) + terminalVal st_end` of a realized `GameTrace`. -/
noncomputable def GameTrace.payoff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} :
    ∀ {hs : List ℝ} {st : GameState K}, GameTrace W K hs st → ℝ
  | [], st, .nil => terminalVal st
  | h :: _, _, .cons _ _ upd rest => h * entropy upd.Q + rest.payoff

/-- Realized payoff of a `MaxStrategy` against a `MinStrategy`. -/
noncomputable def realizedPayoff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} {hs : List ℝ} {st : GameState K}
    (maxStrat : MaxStrategy W K hs st) (minStrat : MinStrategy W K hs st) : ℝ :=
  (playGame maxStrat minStrat).payoff

/-- Build a `MaxStrategy` from a Markov step policy `(reorgAt, updAt)`. -/
def MaxStrategy.ofMarkov {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (K : ℕ)
    (reorgAt : (t : ℕ) → (st : GameState K) → ReorgMove K st)
    (updAt : (t : ℕ) → (h : ℝ) → (st : GameState K) →
      (assign : MinAssign X (reorgAt t st).next) → UpdateMove W K h (reorgAt t st).next assign) :
    ∀ (_t : ℕ) (hs : List ℝ) (st : GameState K), MaxStrategy W K hs st
  | _, [], _ => .nil
  | t, h :: hs, st =>
    .cons (reorgAt t st) (updAt t h st)
      (fun assign => MaxStrategy.ofMarkov W K reorgAt updAt (t + 1) hs (updAt t h st assign).next)

/-- **Max `ε`-achievability** on any nonnegative step list `hs`. -/
theorem gameVal_achievable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) :
    ∀ (hs : List ℝ), (∀ h ∈ hs, 0 ≤ h) → ∀ (st : GameState K) {ε : ℝ}, 0 < ε →
      ∃ strat : MaxStrategy W K hs st, ∀ minStrat : MinStrategy W K hs st,
        gameVal W K hs st - ε ≤ realizedPayoff strat minStrat
  | [], _, st, ε, hε => by
    refine ⟨.nil, ?_⟩
    intro minStrat; cases minStrat
    simp only [realizedPayoff, playGame, GameTrace.payoff, gameVal]
    linarith
  | h :: hs, hnn, st, ε, hε => by
    have hh : 0 ≤ h := hnn h List.mem_cons_self
    have hhs : ∀ r ∈ hs, 0 ≤ r := fun r hr => hnn r (List.mem_cons_of_mem h hr)
    have hbdd := gameVal_step_bdd W hpos K hh hhs st
    have hlt1 : gameVal W K (h :: hs) st - ε / 3 <
        ⨆ reorg : ReorgMove K st, ⨅ assign : MinAssign X reorg.next,
          ⨆ upd : UpdateMove W K h reorg.next assign, h * entropy upd.Q + gameVal W K hs upd.next := by
      change (⨆ reorg : ReorgMove K st, ⨅ assign : MinAssign X reorg.next,
          ⨆ upd : UpdateMove W K h reorg.next assign, h * entropy upd.Q + gameVal W K hs upd.next) - ε / 3 < _
      linarith
    obtain ⟨reorg, hreorg⟩ := exists_lt_of_lt_ciSup hlt1
    have hupd_ex : ∀ assign : MinAssign X reorg.next,
        ∃ upd : UpdateMove W K h reorg.next assign,
          gameVal W K (h :: hs) st - 2 * ε / 3 < h * entropy upd.Q + gameVal W K hs upd.next := by
      intro assign
      have hle_inf : (⨅ a : MinAssign X reorg.next,
            ⨆ upd : UpdateMove W K h reorg.next a, h * entropy upd.Q + gameVal W K hs upd.next) ≤
          ⨆ upd : UpdateMove W K h reorg.next assign, h * entropy upd.Q + gameVal W K hs upd.next :=
        ciInf_le (hbdd.2.1 reorg) assign
      exact exists_lt_of_lt_ciSup (by linarith)
    choose upd hupd using hupd_ex
    have hnext_ex : ∀ assign : MinAssign X reorg.next,
        ∃ strat' : MaxStrategy W K hs (upd assign).next,
          ∀ minNext : MinStrategy W K hs (upd assign).next,
            gameVal W K hs (upd assign).next - ε / 3 ≤ realizedPayoff strat' minNext :=
      fun assign => gameVal_achievable W hpos K hs hhs (upd assign).next (by linarith)
    choose nextMax hnextMax using hnext_ex
    refine ⟨.cons reorg upd nextMax, ?_⟩
    intro minStrat
    cases minStrat with
    | cons assign nextMin =>
      change gameVal W K (h :: hs) st - ε ≤
        h * entropy (upd (assign reorg)).Q +
          realizedPayoff (nextMax (assign reorg)) (nextMin reorg (upd (assign reorg)))
      have h1 := hupd (assign reorg)
      have h2 := hnextMax (assign reorg) (nextMin reorg (upd (assign reorg)))
      linarith

/-- **Min `ε`-achievability** on any nonnegative step list `hs`. -/
theorem gameVal_min_achievable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) :
    ∀ (hs : List ℝ), (∀ h ∈ hs, 0 ≤ h) → ∀ (st : GameState K) {ε : ℝ}, 0 < ε →
      ∃ minStrat : MinStrategy W K hs st, ∀ strat : MaxStrategy W K hs st,
        realizedPayoff strat minStrat ≤ gameVal W K hs st + ε
  | [], _, st, ε, hε => by
    refine ⟨.nil, ?_⟩
    intro strat; cases strat
    simp only [realizedPayoff, playGame, GameTrace.payoff, gameVal]
    linarith
  | h :: hs, hnn, st, ε, hε => by
    have hh : 0 ≤ h := hnn h List.mem_cons_self
    have hhs : ∀ r ∈ hs, 0 ≤ r := fun r hr => hnn r (List.mem_cons_of_mem h hr)
    have hbdd := gameVal_step_bdd W hpos K hh hhs st
    have hassign_ex : ∀ reorg : ReorgMove K st,
        ∃ assign : MinAssign X reorg.next,
          (⨆ upd : UpdateMove W K h reorg.next assign,
            h * entropy upd.Q + gameVal W K hs upd.next) < gameVal W K (h :: hs) st + ε / 2 := by
      intro reorg
      have hle_sup : (⨅ assign : MinAssign X reorg.next,
            ⨆ upd : UpdateMove W K h reorg.next assign,
              h * entropy upd.Q + gameVal W K hs upd.next) ≤ gameVal W K (h :: hs) st :=
        le_ciSup hbdd.2.2 reorg
      exact exists_lt_of_ciInf_lt (by linarith)
    choose assign hassign using hassign_ex
    have hnext_ex : ∀ (reorg : ReorgMove K st) (upd : UpdateMove W K h reorg.next (assign reorg)),
        ∃ minNext : MinStrategy W K hs upd.next,
          ∀ strat' : MaxStrategy W K hs upd.next,
            realizedPayoff strat' minNext ≤ gameVal W K hs upd.next + ε / 2 :=
      fun reorg upd => gameVal_min_achievable W hpos K hs hhs upd.next (by linarith)
    choose nextMin hnextMin using hnext_ex
    refine ⟨.cons assign nextMin, ?_⟩
    intro strat
    cases strat with
    | cons reorg upd nextMax =>
      change h * entropy (upd (assign reorg)).Q +
          realizedPayoff (nextMax (assign reorg)) (nextMin reorg (upd (assign reorg))) ≤
        gameVal W K (h :: hs) st + ε
      have h1 : h * entropy (upd (assign reorg)).Q + gameVal W K hs (upd (assign reorg)).next ≤
          ⨆ u : UpdateMove W K h reorg.next (assign reorg),
            h * entropy u.Q + gameVal W K hs u.next :=
        le_ciSup (hbdd.1 reorg (assign reorg)) (upd (assign reorg))
      have h2 := hassign reorg
      have h3 := hnextMin reorg (upd (assign reorg)) (nextMax (assign reorg))
      linarith

theorem gameVal_lower_of_strategy {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) {hs : List ℝ} (hnn : ∀ h ∈ hs, 0 ≤ h)
    {st : GameState K} {c : ℝ} (strat : MaxStrategy W K hs st)
    (h : ∀ minStrat : MinStrategy W K hs st, c ≤ realizedPayoff strat minStrat) :
    c ≤ gameVal W K hs st := by
  by_contra hlt
  push Not at hlt
  set ε := (gameVal W K hs st - c) / 2
  have hlt' : 0 < c - gameVal W K hs st := sub_pos.mpr hlt
  obtain ⟨minStrat, hmin⟩ := gameVal_min_achievable W hpos K hs hnn st (ε := (c - gameVal W K hs st) / 2)
    (by linarith)
  linarith [h minStrat, hmin strat]

theorem gameVal_upper_of_minStrategy {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) {hs : List ℝ} (hnn : ∀ h ∈ hs, 0 ≤ h)
    {st : GameState K} {c : ℝ} (minStrat : MinStrategy W K hs st)
    (h : ∀ strat : MaxStrategy W K hs st, realizedPayoff strat minStrat ≤ c) :
    gameVal W K hs st ≤ c := by
  by_contra hlt
  push Not at hlt
  have hlt' : 0 < gameVal W K hs st - c := sub_pos.mpr hlt
  obtain ⟨strat, hmax⟩ := gameVal_achievable W hpos K hs hnn st (ε := (gameVal W K hs st - c) / 2)
    (by linarith)
  linarith [h strat, hmax minStrat]

/-- **`V_KD_achievable`** (Track A & Track B DE §5): for every `ε > 0`, there is a deterministic
    `MaxStrategy` achieving at least `V_KD - ε` against every adaptive `MinStrategy`. -/
theorem V_KD_achievable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K D : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ strat : MaxStrategy W K (List.replicate D (1 / (D : ℝ))) (initState K hK R hR),
      ∀ minStrat : MinStrategy W K (List.replicate D (1 / (D : ℝ))) (initState K hK R hR),
        V_KD W K D hK R hR - ε ≤ realizedPayoff strat minStrat :=
  gameVal_achievable W hpos K (List.replicate D (1 / (D : ℝ))) (replicate_nonneg D)
    (initState K hK R hR) hε

/-- **`V_KD_lower_of_strategy`** (Track A & Track B DE §2): any `MaxStrategy` guaranteeing `≥ c`
    against all `MinStrategy` certifies `c ≤ V_KD`. -/
theorem V_KD_lower_of_strategy {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K D : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R)
    {c : ℝ}
    (strat : MaxStrategy W K (List.replicate D (1 / (D : ℝ))) (initState K hK R hR))
    (h : ∀ minStrat : MinStrategy W K (List.replicate D (1 / (D : ℝ))) (initState K hK R hR),
      c ≤ realizedPayoff strat minStrat) :
    c ≤ V_KD W K D hK R hR :=
  gameVal_lower_of_strategy W hpos K (replicate_nonneg D) strat h

/-- **`V_KD_upper_of_minStrategy`**: any `MinStrategy` capping payoff at `≤ c`
    against all `MaxStrategy` certifies `V_KD ≤ c`. -/
theorem V_KD_upper_of_minStrategy {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K D : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R)
    {c : ℝ}
    (minStrat : MinStrategy W K (List.replicate D (1 / (D : ℝ))) (initState K hK R hR))
    (h : ∀ strat : MaxStrategy W K (List.replicate D (1 / (D : ℝ))) (initState K hK R hR),
      realizedPayoff strat minStrat ≤ c) :
    V_KD W K D hK R hR ≤ c :=
  gameVal_upper_of_minStrategy W hpos K (replicate_nonneg D) minStrat h

/-! ### 5. CU §2 Subdivision / Refinement Inequality (`gameVal_refine_le`) -/

/-- Unnormalized entropy functional `entSum H Qacc = -∑ Qacc_y ln Qacc_y + H ln H`,
    equal to `H * entropy (Qacc / H)` whenever `H > 0` and `∑ Qacc = H`, and `0` at `H = 0`. -/
noncomputable def entSum {Y : Type*} [Fintype Y] (H : ℝ) (Qacc : Y → ℝ) : ℝ :=
  -(∑ y : Y, Qacc y * Real.log (Qacc y)) + H * Real.log H

lemma entSum_zero {Y : Type*} [Fintype Y] : entSum (Y := Y) 0 (fun _ => 0) = 0 := by
  simp [entSum]

lemma entSum_eq_mul_entropy {Y : Type*} [Fintype Y] {H : ℝ} (hH : 0 < H) (Q : Simplex Y) :
    entSum H (fun y => H * Q y) = H * entropy Q := by
  unfold entSum entropy
  have hterm : ∀ y : Y, (H * Q y) * Real.log (H * Q y) =
      H * (Q y * Real.log H) + H * (Q y * Real.log (Q y)) := by
    intro y
    by_cases hq : Q y = 0
    · simp [hq]
    · have hqp : 0 < Q y := lt_of_le_of_ne (Q.nonneg y) (Ne.symm hq)
      rw [Real.log_mul hH.ne' hqp.ne']; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Q.sum_eq_one, one_mul]
  ring

/-- Superadditivity of `entSum` (concavity of Shannon entropy without dividing by 0). -/
lemma entSum_add_le {Y : Type*} [Fintype Y] {H₁ H₂ : ℝ} (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    {Q₁ Q₂ : Y → ℝ} (h1_nn : ∀ y, 0 ≤ Q₁ y) (h2_nn : ∀ y, 0 ≤ Q₂ y)
    (h1_sum : ∑ y : Y, Q₁ y = H₁) (h2_sum : ∑ y : Y, Q₂ y = H₂) :
    entSum H₁ Q₁ + entSum H₂ Q₂ ≤ entSum (H₁ + H₂) (fun y => Q₁ y + Q₂ y) := by
  rcases eq_or_lt_of_le hH₁ with rfl | hH1p
  · have hQ1 : ∀ y, Q₁ y = 0 := by
      intro y
      by_contra hne
      have hp : 0 < Q₁ y := lt_of_le_of_ne (h1_nn y) (Ne.symm hne)
      have hge := Finset.single_le_sum (fun z _ => h1_nn z) (Finset.mem_univ y)
      linarith
    simp [entSum, hQ1]
  · rcases eq_or_lt_of_le hH₂ with rfl | hH2p
    · have hQ2 : ∀ y, Q₂ y = 0 := by
        intro y
        by_contra hne
        have hp : 0 < Q₂ y := lt_of_le_of_ne (h2_nn y) (Ne.symm hne)
        have hge := Finset.single_le_sum (fun z _ => h2_nn z) (Finset.mem_univ y)
        linarith
      simp [entSum, hQ2]
    · have hHp : 0 < H₁ + H₂ := add_pos hH1p hH2p
      let p₁ : Simplex Y :=
        { val := fun y => Q₁ y / H₁
          nonneg := fun y => div_nonneg (h1_nn y) hH1p.le
          sum_eq_one := by rw [← Finset.sum_div, h1_sum, div_self hH1p.ne'] }
      let p₂ : Simplex Y :=
        { val := fun y => Q₂ y / H₂
          nonneg := fun y => div_nonneg (h2_nn y) hH2p.le
          sum_eq_one := by rw [← Finset.sum_div, h2_sum, div_self hH2p.ne'] }
      let p : Simplex Y :=
        { val := fun y => (Q₁ y + Q₂ y) / (H₁ + H₂)
          nonneg := fun y => div_nonneg (add_nonneg (h1_nn y) (h2_nn y)) hHp.le
          sum_eq_one := by rw [← Finset.sum_div, Finset.sum_add_distrib, h1_sum, h2_sum, div_self hHp.ne'] }
      have hkl1 : 0 ≤ klDiv p₁ p := by
        apply klDiv_nonneg p₁ p.nonneg _ (le_of_eq p.sum_eq_one)
        intro y hy
        dsimp [p₁, p] at hy ⊢
        have hq1p : 0 < Q₁ y := (div_pos_iff_of_pos_right hH1p).mp hy
        exact div_pos (by linarith [h2_nn y]) hHp
      have hkl2 : 0 ≤ klDiv p₂ p := by
        apply klDiv_nonneg p₂ p.nonneg _ (le_of_eq p.sum_eq_one)
        intro y hy
        dsimp [p₂, p] at hy ⊢
        have hq2p : 0 < Q₂ y := (div_pos_iff_of_pos_right hH2p).mp hy
        exact div_pos (by linarith [h1_nn y]) hHp
      have hsum_kl : H₁ * klDiv p₁ p + H₂ * klDiv p₂ p =
          entSum (H₁ + H₂) (fun y => Q₁ y + Q₂ y) - entSum H₁ Q₁ - entSum H₂ Q₂ := by
        have h1 : H₁ * klDiv p₁ p =
            (∑ y : Y, Q₁ y * Real.log (Q₁ y)) - H₁ * Real.log H₁ -
              ∑ y : Y, Q₁ y * Real.log (p y) := by
          unfold klDiv
          rw [Finset.mul_sum]
          have ht : ∀ y : Y, H₁ * (p₁ y * Real.log (p₁ y / p y)) =
              Q₁ y * Real.log (Q₁ y) - Q₁ y * Real.log H₁ - Q₁ y * Real.log (p y) := by
            intro y
            by_cases hq : Q₁ y = 0
            · simp [p₁, hq]
            · have hqp : 0 < Q₁ y := lt_of_le_of_ne (h1_nn y) (Ne.symm hq)
              have hpp : 0 < p y := div_pos (by linarith [h2_nn y]) hHp
              have hp1 : p₁ y = Q₁ y / H₁ := rfl
              rw [hp1, ← mul_assoc, mul_div_cancel₀ _ hH1p.ne', Real.log_div (div_pos hqp hH1p).ne' hpp.ne',
                Real.log_div hqp.ne' hH1p.ne']
              ring
          simp_rw [ht, Finset.sum_sub_distrib, ← Finset.sum_mul, h1_sum]
        have h2 : H₂ * klDiv p₂ p =
            (∑ y : Y, Q₂ y * Real.log (Q₂ y)) - H₂ * Real.log H₂ -
              ∑ y : Y, Q₂ y * Real.log (p y) := by
          unfold klDiv
          rw [Finset.mul_sum]
          have ht : ∀ y : Y, H₂ * (p₂ y * Real.log (p₂ y / p y)) =
              Q₂ y * Real.log (Q₂ y) - Q₂ y * Real.log H₂ - Q₂ y * Real.log (p y) := by
            intro y
            by_cases hq : Q₂ y = 0
            · simp [p₂, hq]
            · have hqp : 0 < Q₂ y := lt_of_le_of_ne (h2_nn y) (Ne.symm hq)
              have hpp : 0 < p y := div_pos (by linarith [h1_nn y]) hHp
              have hp2 : p₂ y = Q₂ y / H₂ := rfl
              rw [hp2, ← mul_assoc, mul_div_cancel₀ _ hH2p.ne', Real.log_div (div_pos hqp hH2p).ne' hpp.ne',
                Real.log_div hqp.ne' hH2p.ne']
              ring
          simp_rw [ht, Finset.sum_sub_distrib, ← Finset.sum_mul, h2_sum]
        have h3 : ∑ y : Y, (Q₁ y + Q₂ y) * Real.log (p y) =
            (∑ y : Y, (Q₁ y + Q₂ y) * Real.log (Q₁ y + Q₂ y)) - (H₁ + H₂) * Real.log (H₁ + H₂) := by
          have ht : ∀ y : Y, (Q₁ y + Q₂ y) * Real.log (p y) =
              (Q₁ y + Q₂ y) * Real.log (Q₁ y + Q₂ y) - (Q₁ y + Q₂ y) * Real.log (H₁ + H₂) := by
            intro y
            by_cases hq : Q₁ y + Q₂ y = 0
            · simp [p, hq]
            · have hqp : 0 < Q₁ y + Q₂ y := lt_of_le_of_ne (add_nonneg (h1_nn y) (h2_nn y)) (Ne.symm hq)
              dsimp [p]
              rw [Real.log_div hqp.ne' hHp.ne']; ring
          simp_rw [ht, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, h1_sum, h2_sum]
        have hcomb : (∑ y : Y, Q₁ y * Real.log (p y)) + (∑ y : Y, Q₂ y * Real.log (p y)) =
            ∑ y : Y, (Q₁ y + Q₂ y) * Real.log (p y) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro y _; ring
        rw [h1, h2]
        unfold entSum
        linarith
      nlinarith

/-- Per-record CU §2 coupling relation allowing delayed atom extraction from coarse clouds. -/
def RecordRefines (δ : ℝ) : Record → Record → Prop
  | .cloud xf sf, .cloud xc sc => xf ≤ xc ∧ sf ≤ sc
  | .atom xf, .atom xc => xf ≤ xc + δ
  | .atom xf, .cloud xc _ => xf ≤ xc + δ
  | .cloud _ _, .atom _ => False

/-- State-level CU §2 coupling relation (equal length + index-wise `RecordRefines δ`). -/
def Refines {K : ℕ} (δ : ℝ) (sf sc : GameState K) : Prop :=
  ∃ hlen : sf.recs.length = sc.recs.length,
    ∀ i : Fin sf.recs.length, RecordRefines δ sf.recs[i] sc.recs[i.cast hlen]

lemma RecordRefines.refl {δ : ℝ} (hδ : 0 ≤ δ) (r : Record) : RecordRefines δ r r := by
  cases r with
  | cloud x s => exact ⟨le_rfl, le_rfl⟩
  | atom x => simp [RecordRefines, hδ]

lemma Refines.refl {K : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (st : GameState K) : Refines δ st st :=
  ⟨rfl, fun i => RecordRefines.refl hδ st.recs[i]⟩

lemma Refines.length_eq {K : ℕ} {δ : ℝ} {sf sc : GameState K} (h : Refines δ sf sc) :
    sf.recs.length = sc.recs.length := h.1

lemma Refines.get {K : ℕ} {δ : ℝ} {sf sc : GameState K} (h : Refines δ sf sc)
    (i : Fin sf.recs.length) :
    RecordRefines δ sf.recs[i] sc.recs[i.cast h.length_eq] := h.2 i

lemma terminalVal_le_of_refines {K : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {sf sc : GameState K}
    (href : Refines δ sf sc) : terminalVal sf ≤ terminalVal sc + δ := by
  rw [terminalVal_le_iff]
  constructor
  · intro i xf rf hfi
    have hgi := href.get i
    rw [hfi] at hgi
    cases hci : sc.recs[i.cast href.length_eq] with
    | cloud xc rc =>
      rw [hci] at hgi
      have hcm := le_terminalVal_of_cloud sc (i.cast href.length_eq) hci
      linarith [hgi.1, hgi.2]
    | atom _ => rw [hci] at hgi; exact False.elim hgi
  · intro i j xf₁ xf₂ hne hfi hfj
    have hgi := href.get i
    have hgj := href.get j
    rw [hfi] at hgi; rw [hfj] at hgj
    cases hci : sc.recs[i.cast href.length_eq] with
    | cloud xc rc =>
      rw [hci] at hgi; dsimp [RecordRefines] at hgi
      have hrc := sc.rate_nonneg_of_get (i.cast href.length_eq) hci
      have hcm := le_terminalVal_of_cloud sc (i.cast href.length_eq) hci
      exact (min_le_left xf₁ xf₂).trans (by linarith)
    | atom xc₁ =>
      rw [hci] at hgi; dsimp [RecordRefines] at hgi
      cases hcj : sc.recs[j.cast href.length_eq] with
      | cloud xc rc =>
        rw [hcj] at hgj; dsimp [RecordRefines] at hgj
        have hrc := sc.rate_nonneg_of_get (j.cast href.length_eq) hcj
        have hcm := le_terminalVal_of_cloud sc (j.cast href.length_eq) hcj
        exact (min_le_right xf₁ xf₂).trans (by linarith)
      | atom xc₂ =>
        rw [hcj] at hgj; dsimp [RecordRefines] at hgj
        have hne' : i.cast href.length_eq ≠ j.cast href.length_eq :=
          fun heq => hne (fin_ext_val heq)
        have ham := le_terminalVal_of_atoms sc hne' hci hcj
        have hmin : min xf₁ xf₂ ≤ min xc₁ xc₂ + δ := by
          rw [← min_add_add_right]
          exact min_le_min hgi hgj
        linarith

/-- Inside a single coarse block `(s0_c, assign_c)` of target length `h ≤ M`,
    tracks fine state `st_f` at cumulative elapsed time `H_t` and unnormalized output sum `Qacc`. -/
private structure BlockInv {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (K : ℕ) (δ : ℝ) (s0_c : GameState K) (assign_c : MinAssign X s0_c)
    (H_t : ℝ) (Qacc : Y → ℝ) (st_f : GameState K) where
  anc : Fin st_f.recs.length → Fin s0_c.recs.length
  spent : Fin st_f.recs.length → ℝ
  valid : ∀ j : Fin st_f.recs.length,
    match st_f.recs[j], s0_c.recs[anc j] with
    | .cloud xf rf, .cloud xc rc =>
        0 ≤ spent j ∧ spent j ≤ H_t * W.L ∧ spent j ≤ rc ∧ rf ≤ rc - spent j ∧
        xf ≤ xc ∧
        ∀ q : ℝ, 1 ≤ q →
          xf ≤ xc + (∑ y : Y, Qacc y * ell W (assign_c.cloudDist (anc j)) q y) + q * spent j
    | .atom xf, .atom xc =>
        xf ≤ xc + δ + ∑ y : Y, Qacc y * Real.log (W.prob (assign_c.atomInput (anc j)) y)
    | .atom xf, .cloud xc rc =>
        0 ≤ spent j ∧ spent j ≤ H_t * W.L ∧ spent j ≤ rc ∧
        xf ≤ xc ∧
        ∀ q : ℝ, 1 ≤ q →
          xf ≤ xc + (∑ y : Y, Qacc y * ell W (assign_c.cloudDist (anc j)) q y) +
            q * spent j + W.L * H_t
    | .cloud _ _, .atom _ => False
  atom_inj : ∀ j₁ j₂ : Fin st_f.recs.length,
    (s0_c.recs[anc j₁]).isCloud = false → anc j₁ = anc j₂ → j₁ = j₂

/-- Preserving `BlockInv` across an internal fine reorganization. -/
private def BlockInv.reorg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} {δ : ℝ} {s0_c : GameState K} {assign_c : MinAssign X s0_c}
    {H_t : ℝ} (_hH : 0 ≤ H_t) {Qacc : Y → ℝ} {st_f : GameState K}
    (inv : BlockInv W K δ s0_c assign_c H_t Qacc st_f) (rf : ReorgMove K st_f) :
    BlockInv W K δ s0_c assign_c H_t Qacc rf.next where
  anc j := inv.anc (rf.parent j)
  spent j := inv.spent (rf.parent j)
  valid j := by
    have hvr := rf.valid j
    have hvi := inv.valid (rf.parent j)
    cases h2 : rf.next.recs[j] with
    | cloud xf' rf' =>
      cases h1 : st_f.recs[rf.parent j] with
      | cloud xf r0 =>
        simp only [h2, h1] at hvr
        rcases hvr with ⟨rfl, rfl⟩
        cases h0 : s0_c.recs[inv.anc (rf.parent j)] with
        | cloud xc rc => simpa [h1, h0] using hvi
        | atom _ => simp [h1, h0] at hvi
      | atom _ => simp [h2, h1] at hvr
    | atom xf' =>
      cases h1 : st_f.recs[rf.parent j] with
      | cloud xf r0 =>
        simp only [h2, h1] at hvr
        subst hvr
        cases h0 : s0_c.recs[inv.anc (rf.parent j)] with
        | cloud xc rc =>
          simp only [h1, h0] at hvi
          refine ⟨hvi.1, hvi.2.1, hvi.2.2.1, hvi.2.2.2.2.1, ?_⟩
          intro q hq
          linarith [hvi.2.2.2.2.2 q hq, mul_nonneg W.L_nonneg _hH]
        | atom _ => simp [h1, h0] at hvi
      | atom xf =>
        simp only [h2, h1] at hvr
        subst hvr
        cases h0 : s0_c.recs[inv.anc (rf.parent j)] with
        | cloud xc rc => simpa [h1, h0] using hvi
        | atom xc => simpa [h1, h0] using hvi
  atom_inj j₁ j₂ hat heq := by
    have hp1_atom : (st_f.recs[rf.parent j₁]).isCloud = false := by
      have hvi := inv.valid (rf.parent j₁)
      cases h1 : st_f.recs[rf.parent j₁] <;> cases h0 : s0_c.recs[inv.anc (rf.parent j₁)] <;>
        simp_all [Record.isCloud]
    have hmid : rf.parent j₁ = rf.parent j₂ := inv.atom_inj (rf.parent j₁) (rf.parent j₂) hat heq
    exact rf.atom_inj j₁ j₂ hp1_atom hmid

/-- Fine Min assignment induced by `assign_c` via `inv.anc`. -/
private def BlockInv.fineAssign {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} {δ : ℝ} {s0_c : GameState K} {assign_c : MinAssign X s0_c}
    {H_t : ℝ} {Qacc : Y → ℝ} {st_f : GameState K}
    (inv : BlockInv W K δ s0_c assign_c H_t Qacc st_f) : MinAssign X st_f where
  cloudDist i := assign_c.cloudDist (inv.anc i)
  atomInput i := assign_c.atomInput (inv.anc i)

/-- Preserving `BlockInv` across one fine update step of length `h' ≥ 0`. -/
private def BlockInv.update {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} (hpos : W.IsStrictlyPositive) {K : ℕ} {δ : ℝ} {s0_c : GameState K}
    {assign_c : MinAssign X s0_c} {H_t h' : ℝ} (hh' : 0 ≤ h') {Qacc : Y → ℝ}
    {st_f : GameState K} (inv : BlockInv W K δ s0_c assign_c H_t Qacc st_f)
    (uf : UpdateMove W K h' st_f inv.fineAssign) :
    BlockInv W K δ s0_c assign_c (H_t + h') (fun y => Qacc y + h' * uf.Q y) uf.next where
  anc j := inv.anc (uf.parent j)
  spent j :=
    match uf.next.recs[j] with
    | .cloud _ _ => inv.spent (uf.parent j) + h' * uf.spend j
    | .atom _ => inv.spent (uf.parent j)
  valid j := by
    have hvu := uf.valid j
    have hvi := inv.valid (uf.parent j)
    cases h2 : uf.next.recs[j] with
    | cloud xf' rf' =>
      cases h1 : st_f.recs[uf.parent j] with
      | cloud xf rf =>
        simp only [h2, h1, BlockInv.fineAssign] at hvu
        cases h0 : s0_c.recs[inv.anc (uf.parent j)] with
        | cloud xc rc =>
          simp only [h1, h0] at hvi
          rcases hvu with ⟨hsp0, hspL, hhsp, hxf', hrf'⟩
          rcases hvi with ⟨hi0, hiL, hirc, hirf, hix, hiq⟩
          have hrf'_nn : 0 ≤ rf' := uf.next.rate_nonneg_of_get j h2
          have hFbd := F_gain_bounds W hpos (assign_c.cloudDist (inv.anc (uf.parent j))) uf.Q hsp0
          refine ⟨by nlinarith, by nlinarith, by linarith, by linarith, by nlinarith, ?_⟩
          intro q hq
          have htest := F_gain_test W hpos (assign_c.cloudDist (inv.anc (uf.parent j))) uf.Q hq hsp0
          have hq_prev := hiq q hq
          have hsum_add : (∑ y : Y, (Qacc y + h' * uf.Q y) *
                ell W (assign_c.cloudDist (inv.anc (uf.parent j))) q y) =
              (∑ y : Y, Qacc y * ell W (assign_c.cloudDist (inv.anc (uf.parent j))) q y) +
                h' * f_price W (assign_c.cloudDist (inv.anc (uf.parent j))) uf.Q q := by
            unfold f_price
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro y _; ring
          rw [hsum_add]
          nlinarith
        | atom _ => simp [h1, h0] at hvi
      | atom _ => simp [h2, h1] at hvu
    | atom xf' =>
      cases h1 : st_f.recs[uf.parent j] with
      | cloud _ _ => simp [h2, h1] at hvu
      | atom xf =>
        simp only [h2, h1, BlockInv.fineAssign] at hvu
        cases h0 : s0_c.recs[inv.anc (uf.parent j)] with
        | cloud xc rc =>
          simp only [h1, h0] at hvi
          rcases hvi with ⟨hi0, hiL, hirc, hix, hiq⟩
          have hlog_np : ∑ y : Y, uf.Q y * Real.log (W.prob (assign_c.atomInput (inv.anc (uf.parent j))) y) ≤ 0 :=
            Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (uf.Q.nonneg y) (W.log_prob_le_zero _ y))
          refine ⟨hi0, by nlinarith [W.L_nonneg], hirc, by nlinarith, ?_⟩
          intro q hq
          have hq_prev := hiq q hq
          have hfp_lo : -W.L ≤ f_price W (assign_c.cloudDist (inv.anc (uf.parent j))) uf.Q q :=
            (f_price_bounds W hpos _ uf.Q (lt_of_lt_of_le zero_lt_one hq)).1
          have hsum_add : (∑ y : Y, (Qacc y + h' * uf.Q y) *
                ell W (assign_c.cloudDist (inv.anc (uf.parent j))) q y) =
              (∑ y : Y, Qacc y * ell W (assign_c.cloudDist (inv.anc (uf.parent j))) q y) +
                h' * f_price W (assign_c.cloudDist (inv.anc (uf.parent j))) uf.Q q := by
            unfold f_price
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro y _; ring
          rw [hsum_add]
          nlinarith
        | atom xc =>
          simp only [h1, h0] at hvi
          have hsum_add : (∑ y : Y, (Qacc y + h' * uf.Q y) *
                Real.log (W.prob (assign_c.atomInput (inv.anc (uf.parent j))) y)) =
              (∑ y : Y, Qacc y * Real.log (W.prob (assign_c.atomInput (inv.anc (uf.parent j))) y)) +
                h' * ∑ y : Y, uf.Q y * Real.log (W.prob (assign_c.atomInput (inv.anc (uf.parent j))) y) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro y _; ring
          rw [hsum_add]
          linarith
  atom_inj j₁ j₂ hat heq := by
    have hp1_atom : (st_f.recs[uf.parent j₁]).isCloud = false := by
      have hvi := inv.valid (uf.parent j₁)
      cases h1 : st_f.recs[uf.parent j₁] <;> cases h0 : s0_c.recs[inv.anc (uf.parent j₁)] <;>
        simp_all [Record.isCloud]
    have hmid : uf.parent j₁ = uf.parent j₂ := inv.atom_inj (uf.parent j₁) (uf.parent j₂) hat heq
    exact uf.atom_inj j₁ j₂ hp1_atom hmid

/-- Closing a coarse block of length `h > 0` (`W.L * h ≤ δ`): converts `BlockInv` into a valid
    coarse `UpdateMove` whose target state refines `st_f` with slack `δ`. -/
private lemma BlockInv.finish {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} {δ h : ℝ} (hh : 0 < h) (hLh : W.L * h ≤ δ)
    {s0_c : GameState K} {assign_c : MinAssign X s0_c}
    {Qacc : Y → ℝ} (hQ_nn : ∀ y, 0 ≤ Qacc y) (hQ_sum : ∑ y : Y, Qacc y = h)
    {st_f : GameState K} (inv : BlockInv W K δ s0_c assign_c h Qacc st_f) :
    ∃ upd_c : UpdateMove W K h s0_c assign_c,
      entSum h Qacc = h * entropy upd_c.Q ∧ Refines δ st_f upd_c.next := by
  let Q_c : Simplex Y :=
    { val := fun y => Qacc y / h
      nonneg := fun y => div_nonneg (hQ_nn y) hh.le
      sum_eq_one := by rw [← Finset.sum_div, hQ_sum, div_self hh.ne'] }
  have hQ_eq : (fun y => h * Q_c y) = Qacc := by
    funext y; dsimp [Q_c]; exact mul_div_cancel₀ _ hh.ne'
  have hent : entSum h Qacc = h * entropy Q_c := by
    rw [← hQ_eq, entSum_eq_mul_entropy hh Q_c]
  let b_c : Fin st_f.recs.length → ℝ := fun j => inv.spent j / h
  let nextRecs : List Record :=
    List.ofFn (fun j : Fin st_f.recs.length =>
      match s0_c.recs[inv.anc j] with
      | .cloud xc rc =>
          Record.cloud (xc + h * F_gain W (assign_c.cloudDist (inv.anc j)) Q_c (b_c j))
            (rc - h * b_c j)
      | .atom xc =>
          Record.atom (xc + h * ∑ y : Y, Q_c y * Real.log (W.prob (assign_c.atomInput (inv.anc j)) y)))
  let nextSt : GameState K :=
    { recs := nextRecs
      len_pos := by simpa [nextRecs] using st_f.len_pos
      len_le := by simpa [nextRecs] using st_f.len_le
      has_cloud := by
        obtain ⟨j, hj⟩ := st_f.exists_cloud_idx
        have hvi := inv.valid j
        cases hfj : st_f.recs[j] with
        | cloud xf rf =>
          cases h0 : s0_c.recs[inv.anc j] with
          | cloud xc rc =>
            refine ⟨Record.cloud (xc + h * F_gain W (assign_c.cloudDist (inv.anc j)) Q_c (b_c j))
              (rc - h * b_c j), ?_, rfl⟩
            rw [List.mem_ofFn]
            exact ⟨j, by simp [h0]⟩
          | atom _ => simp [hfj, h0] at hvi
        | atom _ => simp [hfj, Record.isCloud] at hj
      rate_nonneg := by
        intro x' s' hmem
        rw [List.mem_ofFn] at hmem
        obtain ⟨j, hj⟩ := hmem
        have hvi := inv.valid j
        cases h0 : s0_c.recs[inv.anc j] with
        | cloud xc rc =>
          simp only [h0, Record.cloud.injEq] at hj
          rcases hj with ⟨_, rfl⟩
          have hsp_le : inv.spent j ≤ rc := by
            cases hfj : st_f.recs[j] <;> simp only [hfj, h0] at hvi
            · exact hvi.2.2.1
            · exact hvi.2.2.1
          have hmul : h * b_c j = inv.spent j := mul_div_cancel₀ _ hh.ne'
          linarith
        | atom _ => simp [h0] at hj }
  let upd_c : UpdateMove W K h s0_c assign_c :=
    { Q := Q_c
      next := nextSt
      parent := fun j => inv.anc ⟨j.1, by have := j.2; simp [nextSt, nextRecs] at this; exact this⟩
      spend := fun j => b_c ⟨j.1, by have := j.2; simp [nextSt, nextRecs] at this; exact this⟩
      valid := fun j => by
        let j0 : Fin st_f.recs.length := ⟨j.1, by have := j.2; simp [nextSt, nextRecs] at this; exact this⟩
        have hvi := inv.valid j0
        have hget : nextSt.recs[j] =
            match s0_c.recs[inv.anc j0] with
            | .cloud xc rc =>
                Record.cloud (xc + h * F_gain W (assign_c.cloudDist (inv.anc j0)) Q_c (b_c j0))
                  (rc - h * b_c j0)
            | .atom xc =>
                Record.atom (xc + h * ∑ y : Y, Q_c y * Real.log (W.prob (assign_c.atomInput (inv.anc j0)) y)) := by
          simp [nextSt, nextRecs, j0]
        change match nextSt.recs[j], s0_c.recs[inv.anc j0] with
          | .cloud x' s', .cloud x s =>
              0 ≤ b_c j0 ∧ b_c j0 ≤ W.L ∧ h * b_c j0 ≤ s ∧
              x' = x + h * F_gain W (assign_c.cloudDist (inv.anc j0)) Q_c (b_c j0) ∧
              s' = s - h * b_c j0
          | .atom x', .atom x =>
              x' = x + h * ∑ y : Y, Q_c y * Real.log (W.prob (assign_c.atomInput (inv.anc j0)) y)
          | _, _ => False
        rw [hget]
        cases h0 : s0_c.recs[inv.anc j0] with
        | cloud xc rc =>
          have hsp : 0 ≤ inv.spent j0 ∧ inv.spent j0 ≤ h * W.L ∧ inv.spent j0 ≤ rc := by
            cases hfj : st_f.recs[j0] <;> simp only [hfj, h0] at hvi
            · exact ⟨hvi.1, hvi.2.1, hvi.2.2.1⟩
            · exact ⟨hvi.1, hvi.2.1, hvi.2.2.1⟩
          refine ⟨div_nonneg hsp.1 hh.le, (div_le_iff₀ hh).mpr (by linarith [hsp.2.1]), ?_, rfl, rfl⟩
          rw [show h * b_c j0 = inv.spent j0 from mul_div_cancel₀ _ hh.ne']
          exact hsp.2.2
        | atom xc => rfl
      atom_inj := fun j₁ j₂ hat heq => by
        let i₁ : Fin st_f.recs.length := ⟨j₁.1, by have := j₁.2; simp [nextSt, nextRecs] at this; exact this⟩
        let i₂ : Fin st_f.recs.length := ⟨j₂.1, by have := j₂.2; simp [nextSt, nextRecs] at this; exact this⟩
        exact fin_ext_val (inv.atom_inj i₁ i₂ hat heq) }
  refine ⟨upd_c, hent, ?_⟩
  have hlen_u : st_f.recs.length = upd_c.next.recs.length := by simp [upd_c, nextSt, nextRecs]
  refine ⟨hlen_u, ?_⟩
  intro j0
  have hvi := inv.valid j0
  have hget : upd_c.next.recs[j0.cast hlen_u] =
      match s0_c.recs[inv.anc j0] with
      | .cloud xc rc =>
          Record.cloud (xc + h * F_gain W (assign_c.cloudDist (inv.anc j0)) Q_c (b_c j0))
            (rc - h * b_c j0)
      | .atom xc =>
          Record.atom (xc + h * ∑ y : Y, Q_c y * Real.log (W.prob (assign_c.atomInput (inv.anc j0)) y)) :=
    List.getElem_ofFn _
  rw [hget]
  have hmul : h * b_c j0 = inv.spent j0 := mul_div_cancel₀ _ hh.ne'
  cases hfj : st_f.recs[j0] with
  | cloud xf rf =>
    cases h0 : s0_c.recs[inv.anc j0] with
    | cloud xc rc =>
      simp only [hfj, h0] at hvi
      rcases hvi with ⟨_, _, _, hirf, hix, hiq⟩
      have hF_ge : (xf - xc) / h ≤ F_gain W (assign_c.cloudDist (inv.anc j0)) Q_c (b_c j0) := by
        apply F_gain_lower
        · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hix) hh.le
        · intro u hu
          rw [div_le_iff₀ hh]
          have hq := hiq u hu
          have hfp : h * f_price W (assign_c.cloudDist (inv.anc j0)) Q_c u =
              ∑ y : Y, Qacc y * ell W (assign_c.cloudDist (inv.anc j0)) u y := by
            unfold f_price
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro y _
            dsimp [Q_c]; field_simp [hh.ne']
          have hub : (f_price W (assign_c.cloudDist (inv.anc j0)) Q_c u + u * b_c j0) * h =
              (∑ y : Y, Qacc y * ell W (assign_c.cloudDist (inv.anc j0)) u y) + u * inv.spent j0 := by
            rw [add_mul, mul_comm _ h, hfp]
            have : u * b_c j0 * h = u * inv.spent j0 := by
              rw [mul_assoc, mul_comm (b_c j0) h, hmul]
            linarith
          linarith
      have hxf_le : xf ≤ xc + h * F_gain W (assign_c.cloudDist (inv.anc j0)) Q_c (b_c j0) := by
        have := (div_le_iff₀ hh).mp hF_ge; linarith
      exact ⟨hxf_le, by linarith⟩
    | atom _ => simp [hfj, h0] at hvi
  | atom xf =>
    cases h0 : s0_c.recs[inv.anc j0] with
    | cloud xc rc =>
      simp only [hfj, h0] at hvi
      rcases hvi with ⟨_, _, _, hix, hiq⟩
      have hF_ge : (xf - xc - W.L * h) / h ≤ F_gain W (assign_c.cloudDist (inv.anc j0)) Q_c (b_c j0) := by
        apply F_gain_lower
        · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [W.L_nonneg]) hh.le
        · intro u hu
          rw [div_le_iff₀ hh]
          have hq := hiq u hu
          have hfp : h * f_price W (assign_c.cloudDist (inv.anc j0)) Q_c u =
              ∑ y : Y, Qacc y * ell W (assign_c.cloudDist (inv.anc j0)) u y := by
            unfold f_price
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro y _
            dsimp [Q_c]; field_simp [hh.ne']
          have hub : (f_price W (assign_c.cloudDist (inv.anc j0)) Q_c u + u * b_c j0) * h =
              (∑ y : Y, Qacc y * ell W (assign_c.cloudDist (inv.anc j0)) u y) + u * inv.spent j0 := by
            rw [add_mul, mul_comm _ h, hfp]
            have : u * b_c j0 * h = u * inv.spent j0 := by
              rw [mul_assoc, mul_comm (b_c j0) h, hmul]
            linarith
          linarith
      have hxf_le : xf - W.L * h ≤ xc + h * F_gain W (assign_c.cloudDist (inv.anc j0)) Q_c (b_c j0) := by
        have := (div_le_iff₀ hh).mp hF_ge; linarith
      dsimp [RecordRefines]; linarith
    | atom xc =>
      simp only [hfj, h0] at hvi
      have hsum : h * ∑ y : Y, Q_c y * Real.log (W.prob (assign_c.atomInput (inv.anc j0)) y) =
          ∑ y : Y, Qacc y * Real.log (W.prob (assign_c.atomInput (inv.anc j0)) y) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        dsimp [Q_c]; field_simp [hh.ne']
      dsimp [RecordRefines]; linarith

/-- Inner fine-block induction for CU §2. -/
private lemma refine_block_aux {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ)
    {δ h : ℝ} (hh : 0 < h) (hLh : W.L * h ≤ δ)
    {s0_c : GameState K} {assign_c : MinAssign X s0_c}
    {rest_f : List ℝ} (hrest_f : ∀ r ∈ rest_f, 0 ≤ r)
    {V_c : GameState K → ℝ}
    (hV_bdd : BddAbove (Set.range (fun upd : UpdateMove W K h s0_c assign_c =>
      h * entropy upd.Q + V_c upd.next)))
    (hV_ref : ∀ sf_end sc_end : GameState K, Refines δ sf_end sc_end →
      gameVal W K rest_f sf_end ≤ V_c sc_end + δ) :
    ∀ (rem : List ℝ), (∀ r ∈ rem, 0 ≤ r) →
      ∀ (H_t E_t : ℝ) (Qacc : Y → ℝ) (st_f : GameState K),
        0 ≤ H_t → H_t + rem.sum = h →
        (∀ y, 0 ≤ Qacc y) → (∑ y : Y, Qacc y = H_t) → E_t ≤ entSum H_t Qacc →
        BlockInv W K δ s0_c assign_c H_t Qacc st_f →
        E_t + gameVal W K (rem ++ rest_f) st_f ≤
          (⨆ upd_c : UpdateMove W K h s0_c assign_c, h * entropy upd_c.Q + V_c upd_c.next) + δ
  | [], _, H_t, E_t, Qacc, st_f, _, hsum_eq, hQ_nn, hQ_sum, hE, inv => by
    simp only [List.sum_nil, add_zero] at hsum_eq
    subst hsum_eq
    simp only [List.nil_append]
    obtain ⟨upd_c, hent, href⟩ := inv.finish hh hLh hQ_nn hQ_sum
    have h1 := hV_ref st_f upd_c.next href
    have h2 := le_ciSup hV_bdd upd_c
    linarith
  | h' :: rem', hrem, H_t, E_t, Qacc, st_f, hH_nn, hsum_eq, hQ_nn, hQ_sum, hE, inv => by
    have hh' : 0 ≤ h' := hrem h' List.mem_cons_self
    have hrem' : ∀ r ∈ rem', 0 ≤ r := fun r hr => hrem r (List.mem_cons_of_mem h' hr)
    have htail_nn : ∀ r ∈ rem' ++ rest_f, 0 ≤ r := by
      intro r hr; rcases List.mem_append.mp hr with h1 | h2
      · exact hrem' r h1
      · exact hrest_f r h2
    have hbdd := gameVal_step_bdd W hpos K hh' htail_nn st_f
    rw [List.cons_append]
    unfold gameVal stepVal
    rw [← le_sub_iff_add_le']
    apply ciSup_le
    intro reorg_f
    let inv1 := inv.reorg hH_nn reorg_f
    refine (ciInf_le (hbdd.2.1 reorg_f) inv1.fineAssign).trans ?_
    apply ciSup_le
    intro upd_f
    rw [le_sub_iff_add_le']
    have hE' : E_t + h' * entropy upd_f.Q ≤ entSum (H_t + h') (fun y => Qacc y + h' * upd_f.Q y) := by
      have hsub : entSum h' (fun y => h' * upd_f.Q y) = h' * entropy upd_f.Q := by
        rcases eq_or_lt_of_le hh' with rfl | hh'p
        · simp [entSum]
        · exact entSum_eq_mul_entropy hh'p upd_f.Q
      have hadd := entSum_add_le hH_nn hh' hQ_nn (fun y => mul_nonneg hh' (upd_f.Q.nonneg y))
        hQ_sum (by rw [← Finset.mul_sum, upd_f.Q.sum_eq_one, mul_one])
      linarith
    have ih := refine_block_aux W hpos K hh hLh hrest_f hV_bdd hV_ref rem' hrem'
      (H_t + h') (E_t + h' * entropy upd_f.Q) (fun y => Qacc y + h' * upd_f.Q y) upd_f.next
      (add_nonneg hH_nn hh')
      (by simp only [List.sum_cons] at hsum_eq; linarith)
      (fun y => add_nonneg (hQ_nn y) (mul_nonneg hh' (upd_f.Q.nonneg y)))
      (by rw [Finset.sum_add_distrib, hQ_sum, ← Finset.mul_sum, upd_f.Q.sum_eq_one, mul_one])
      hE'
      (inv1.update hpos hh' upd_f)
    linarith

/-- Factored-out coarse reorganization + initial `BlockInv` for CU §2 (keeps elaboration fast). -/
private lemma Refines.matchReorgInit {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {K : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {sf sc : GameState K}
    (href : Refines δ sf sc) (reorg_f0 : ReorgMove K sf) :
    ∃ reorg_c : ReorgMove K sc, ∀ assign_c : MinAssign X reorg_c.next,
      Nonempty (BlockInv W K δ reorg_c.next assign_c 0 (fun _ => 0) reorg_f0.next) := by
  let nextRecs_c : List Record :=
    List.ofFn (fun j : Fin reorg_f0.next.recs.length =>
      let p := (reorg_f0.parent j).cast href.length_eq
      match reorg_f0.next.recs[j], sc.recs[p] with
      | .cloud _ _, .cloud xc rc => Record.cloud xc rc
      | .atom _, .cloud xc _ => Record.atom xc
      | .atom _, .atom xc => Record.atom xc
      | .cloud _ _, .atom xc => Record.atom xc)
  let nextSt_c : GameState K :=
    { recs := nextRecs_c
      len_pos := by simpa [nextRecs_c] using reorg_f0.next.len_pos
      len_le := by simpa [nextRecs_c] using reorg_f0.next.len_le
      has_cloud := by
        obtain ⟨j, hj⟩ := reorg_f0.next.exists_cloud_idx
        have hvr := reorg_f0.valid j
        have hrf := href.get (reorg_f0.parent j)
        cases h2 : reorg_f0.next.recs[j] with
        | cloud xf rf =>
          cases h1 : sf.recs[reorg_f0.parent j] with
          | cloud xf0 rf0 =>
            cases h0c : sc.recs[(reorg_f0.parent j).cast href.length_eq] with
            | cloud xc rc =>
              refine ⟨Record.cloud xc rc, ?_, rfl⟩
              rw [List.mem_ofFn]; exact ⟨j, by simp [h2, h0c]⟩
            | atom _ => simp [h1, h0c, RecordRefines] at hrf
          | atom _ => simp [h2, h1] at hvr
        | atom _ => simp [h2, Record.isCloud] at hj
      rate_nonneg := by
        intro x' s' hmem
        rw [List.mem_ofFn] at hmem
        obtain ⟨j, hj⟩ := hmem
        dsimp only at hj
        cases h2 : reorg_f0.next.recs[j] <;>
          cases h0c : sc.recs[(reorg_f0.parent j).cast href.length_eq] <;>
          simp only [h2, h0c] at hj
        · simp only [Record.cloud.injEq] at hj
          rcases hj with ⟨_, rfl⟩
          exact sc.rate_nonneg_of_get ((reorg_f0.parent j).cast href.length_eq) h0c
        · simp at hj
        · simp at hj
        · simp at hj }
  have hlen_rc : reorg_f0.next.recs.length = nextSt_c.recs.length := by simp [nextSt_c, nextRecs_c]
  let reorg_c : ReorgMove K sc :=
    { next := nextSt_c
      parent := fun j => (reorg_f0.parent (j.cast hlen_rc.symm)).cast href.length_eq
      valid := fun j => by
        let j0 : Fin reorg_f0.next.recs.length := j.cast hlen_rc.symm
        have hvr := reorg_f0.valid j0
        have hrf := href.get (reorg_f0.parent j0)
        have hget : nextSt_c.recs[j] =
            match reorg_f0.next.recs[j0], sc.recs[(reorg_f0.parent j0).cast href.length_eq] with
            | .cloud _ _, .cloud xc rc => Record.cloud xc rc
            | .atom _, .cloud xc _ => Record.atom xc
            | .atom _, .atom xc => Record.atom xc
            | .cloud _ _, .atom xc => Record.atom xc := List.getElem_ofFn _
        change match nextSt_c.recs[j], sc.recs[(reorg_f0.parent j0).cast href.length_eq] with
          | .cloud x' s', .cloud x s => x' = x ∧ s' = s
          | .atom x', .cloud x _ => x' = x
          | .atom x', .atom x => x' = x
          | .cloud _ _, .atom _ => False
        rw [hget]
        cases h2 : reorg_f0.next.recs[j0] <;> cases h1 : sf.recs[reorg_f0.parent j0] <;>
          cases h0c : sc.recs[(reorg_f0.parent j0).cast href.length_eq] <;>
          simp only [h2, h1, h0c, RecordRefines, and_self] at hvr hrf ⊢
      atom_inj := fun j₁ j₂ hat heq => by
        let i₁ : Fin reorg_f0.next.recs.length := j₁.cast hlen_rc.symm
        let i₂ : Fin reorg_f0.next.recs.length := j₂.cast hlen_rc.symm
        have hrf := href.get (reorg_f0.parent i₁)
        have hat_c : (sc.recs[(reorg_f0.parent i₁).cast href.length_eq]).isCloud = false := hat
        have hat_f : (sf.recs[reorg_f0.parent i₁]).isCloud = false := by
          cases h1 : sf.recs[reorg_f0.parent i₁] <;>
            cases h0c : sc.recs[(reorg_f0.parent i₁).cast href.length_eq]
          · rw [h0c] at hat_c; simp [Record.isCloud] at hat_c
          · rw [h1, h0c] at hrf; exact False.elim hrf
          · rfl
          · rfl
        exact fin_ext_val (reorg_f0.atom_inj i₁ i₂ hat_f (fin_ext_val heq)) }
  refine ⟨reorg_c, fun assign_c => ⟨{
    anc := fun j => j.cast hlen_rc
    spent := fun _ => 0
    valid := fun j => by
      have hvr := reorg_f0.valid j
      have hrf := href.get (reorg_f0.parent j)
      have hget : reorg_c.next.recs[j.cast hlen_rc] =
          match reorg_f0.next.recs[j], sc.recs[(reorg_f0.parent j).cast href.length_eq] with
          | .cloud _ _, .cloud xc rc => Record.cloud xc rc
          | .atom _, .cloud xc _ => Record.atom xc
          | .atom _, .atom xc => Record.atom xc
          | .cloud _ _, .atom xc => Record.atom xc := List.getElem_ofFn _
      change match reorg_f0.next.recs[j], reorg_c.next.recs[j.cast hlen_rc] with
        | .cloud xf rf, .cloud xc rc =>
            0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0 * W.L ∧ (0 : ℝ) ≤ rc ∧ rf ≤ rc - 0 ∧ xf ≤ xc ∧
            ∀ q : ℝ, 1 ≤ q →
              xf ≤ xc + (∑ y : Y, 0 * ell W (assign_c.cloudDist (j.cast hlen_rc)) q y) + q * 0
        | .atom xf, .atom xc =>
            xf ≤ xc + δ + ∑ y : Y, 0 * Real.log (W.prob (assign_c.atomInput (j.cast hlen_rc)) y)
        | .atom xf, .cloud xc rc =>
            0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0 * W.L ∧ (0 : ℝ) ≤ rc ∧ xf ≤ xc ∧
            ∀ q : ℝ, 1 ≤ q →
              xf ≤ xc + (∑ y : Y, 0 * ell W (assign_c.cloudDist (j.cast hlen_rc)) q y) + q * 0 + W.L * 0
        | .cloud _ _, .atom _ => False
      rw [hget]
      cases h2 : reorg_f0.next.recs[j] with
      | cloud xf rf =>
        cases h1 : sf.recs[reorg_f0.parent j] with
        | cloud xf0 rf0 =>
          cases h0c : sc.recs[(reorg_f0.parent j).cast href.length_eq] with
          | cloud xc rc =>
            simp only [h2, h1] at hvr; rcases hvr with ⟨rfl, rfl⟩
            simp only [h1, h0c, RecordRefines] at hrf
            refine ⟨le_rfl, by simp, sc.rate_nonneg_of_get _ h0c, by linarith [hrf.2], hrf.1, ?_⟩
            intro q _; simp [hrf.1]
          | atom _ => simp [h1, h0c, RecordRefines] at hrf
        | atom _ => simp [h2, h1] at hvr
      | atom xf =>
        cases h1 : sf.recs[reorg_f0.parent j] with
        | cloud xf0 rf0 =>
          cases h0c : sc.recs[(reorg_f0.parent j).cast href.length_eq] with
          | cloud xc rc =>
            simp only [h2, h1] at hvr; subst hvr
            simp only [h1, h0c, RecordRefines] at hrf
            simp; linarith [hrf.1]
          | atom _ => simp [h1, h0c, RecordRefines] at hrf
        | atom xf0 =>
          cases h0c : sc.recs[(reorg_f0.parent j).cast href.length_eq] with
          | cloud xc rc =>
            simp only [h2, h1] at hvr; subst hvr
            simp only [h1, h0c, RecordRefines] at hrf
            simp [hrf]
          | atom xc =>
            simp only [h2, h1] at hvr; subst hvr
            simp only [h1, h0c, RecordRefines] at hrf
            simp [hrf]
    atom_inj := fun _ _ _ heq => fin_ext_val heq }⟩⟩

/-- Full CU §2 refinement theorem on aligned states `Refines (W.L * M) sf sc`. -/
lemma gameVal_refine_le_aux {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ (subs : List (List ℝ)),
      (∀ blk ∈ subs, blk ≠ [] ∧ 0 < blk.sum ∧ blk.sum ≤ M ∧ ∀ r ∈ blk, 0 ≤ r) →
      ∀ (sf sc : GameState K), Refines (W.L * M) sf sc →
        gameVal W K subs.flatten sf ≤ gameVal W K (subs.map List.sum) sc + W.L * M
  | [], _, sf, sc, href => by
    simp only [List.flatten_nil, List.map_nil, gameVal]
    exact terminalVal_le_of_refines (mul_nonneg W.L_nonneg hM) href
  | blk :: subs', hsubs, sf, sc, href => by
    have hblk := hsubs blk List.mem_cons_self
    have hsubs' : ∀ b ∈ subs', b ≠ [] ∧ 0 < b.sum ∧ b.sum ≤ M ∧ ∀ r ∈ b, 0 ≤ r :=
      fun b hb => hsubs b (List.mem_cons_of_mem blk hb)
    rcases blk with _ | ⟨h0, blk'⟩
    · exact absurd rfl hblk.1
    set h : ℝ := (h0 :: blk').sum
    have hh_pos : 0 < h := hblk.2.1
    have hh_le_M : h ≤ M := hblk.2.2.1
    have h0_nn : 0 ≤ h0 := hblk.2.2.2 h0 List.mem_cons_self
    have hblk'_nn : ∀ r ∈ blk', 0 ≤ r := fun r hr => hblk.2.2.2 r (List.mem_cons_of_mem h0 hr)
    have hflat_nn : ∀ r ∈ subs'.flatten, 0 ≤ r := by
      intro r hr
      obtain ⟨b, hb, hrb⟩ := List.mem_flatten.mp hr
      exact (hsubs' b hb).2.2.2 r hrb
    have htail_nn : ∀ r ∈ blk' ++ subs'.flatten, 0 ≤ r := by
      intro r hr; rcases List.mem_append.mp hr with h1 | h2
      · exact hblk'_nn r h1
      · exact hflat_nn r h2
    have hmap_nn : ∀ r ∈ subs'.map List.sum, 0 ≤ r := by
      intro r hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
      exact (hsubs' b hb).2.1.le
    have hbdd_f := gameVal_step_bdd W hpos K h0_nn htail_nn sf
    have hbdd_c := gameVal_step_bdd W hpos K hh_pos.le hmap_nn sc
    have ih := gameVal_refine_le_aux W hpos K hM subs' hsubs'
    rw [List.flatten_cons, List.cons_append, List.map_cons]
    unfold gameVal stepVal
    apply ciSup_le
    intro reorg_f0
    obtain ⟨reorg_c, hinv0⟩ := href.matchReorgInit W (mul_nonneg W.L_nonneg hM) reorg_f0
    have hsup_c := le_ciSup hbdd_c.2.2 reorg_c
    refine le_trans ?_ (add_le_add hsup_c le_rfl)
    rw [← sub_le_iff_le_add]
    apply le_ciInf
    intro assign_c
    rw [sub_le_iff_le_add]
    obtain ⟨inv0⟩ := hinv0 assign_c
    refine (ciInf_le (hbdd_f.2.1 reorg_f0) inv0.fineAssign).trans ?_
    apply ciSup_le
    intro upd_f0
    have hE0 : h0 * entropy upd_f0.Q ≤ entSum h0 (fun y => h0 * upd_f0.Q y) := by
      rcases eq_or_lt_of_le h0_nn with rfl | h0p
      · simp [entSum]
      · exact le_of_eq (entSum_eq_mul_entropy h0p upd_f0.Q).symm
    have hinv1 := inv0.update hpos h0_nn upd_f0
    have hQacc_eq : (fun y => (0 : ℝ) + h0 * upd_f0.Q y) = fun y => h0 * upd_f0.Q y := by
      funext y; simp
    rw [zero_add, hQacc_eq] at hinv1
    exact refine_block_aux W hpos K hh_pos (mul_le_mul_of_nonneg_left hh_le_M W.L_nonneg)
      hflat_nn (hbdd_c.1 reorg_c assign_c) ih blk' hblk'_nn
      h0 (h0 * entropy upd_f0.Q) (fun y => h0 * upd_f0.Q y) upd_f0.next
      h0_nn (by simp [h])
      (fun y => mul_nonneg h0_nn (upd_f0.Q.nonneg y))
      (by rw [← Finset.mul_sum, upd_f0.Q.sum_eq_one, mul_one])
      hE0 hinv1

/-- **CU §2 Refinement Inequality**: subdividing every step of a coarse partition into
    nonempty nonnegative substeps with max coarse step `≤ M` increases `gameVal` by at most `W.L * M`. -/
theorem gameVal_refine_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (subs : List (List ℝ))
    (hsubs : ∀ blk ∈ subs, blk ≠ [] ∧ 0 < blk.sum ∧ blk.sum ≤ M ∧ ∀ r ∈ blk, 0 ≤ r)
    (st : GameState K) :
    gameVal W K subs.flatten st ≤ gameVal W K (subs.map List.sum) st + W.L * M :=
  gameVal_refine_le_aux W hpos K hM subs hsubs st st (Refines.refl (mul_nonneg W.L_nonneg hM) st)

/-! ### 6. CU §3 Quantitative Step-Size Coupling (`gameVal_step_modulus`) and Mesh Limit (`v_K`) -/

/-- Same-type per-record coupling for quantitative step-size continuity. -/
def RecordClose (α β : ℝ) : Record → Record → Prop
  | .cloud x₁ r₁, .cloud x₂ r₂ => x₁ ≤ x₂ + α ∧ r₁ ≤ r₂ + β
  | .atom x₁, .atom x₂ => x₁ ≤ x₂ + α
  | _, _ => False

def StateClose {K : ℕ} (α β : ℝ) (s₁ s₂ : GameState K) : Prop :=
  ∃ hlen : s₁.recs.length = s₂.recs.length,
    ∀ i : Fin s₁.recs.length, RecordClose α β s₁.recs[i] s₂.recs[i.cast hlen]

lemma RecordClose.refl {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (r : Record) :
    RecordClose α β r r := by
  cases r with
  | cloud x s => exact ⟨by linarith, by linarith⟩
  | atom x => simp [RecordClose, hα]

lemma StateClose.refl {K : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (st : GameState K) :
    StateClose α β st st :=
  ⟨rfl, fun i => RecordClose.refl hα hβ st.recs[i]⟩

lemma StateClose.length_eq {K : ℕ} {α β : ℝ} {s₁ s₂ : GameState K} (h : StateClose α β s₁ s₂) :
    s₁.recs.length = s₂.recs.length := h.1

lemma StateClose.get {K : ℕ} {α β : ℝ} {s₁ s₂ : GameState K} (h : StateClose α β s₁ s₂)
    (i : Fin s₁.recs.length) :
    RecordClose α β s₁.recs[i] s₂.recs[i.cast h.length_eq] := h.2 i

lemma terminalVal_le_of_close {K : ℕ} {α β : ℝ} (hβ : 0 ≤ β) {s₁ s₂ : GameState K}
    (hcl : StateClose α β s₁ s₂) : terminalVal s₁ ≤ terminalVal s₂ + α + β := by
  rw [terminalVal_le_iff]
  constructor
  · intro i x₁ r₁ h1
    have hg := hcl.get i
    rw [h1] at hg
    cases h2 : s₂.recs[i.cast hcl.length_eq] with
    | cloud x₂ r₂ =>
      rw [h2] at hg; dsimp [RecordClose] at hg
      linarith [le_terminalVal_of_cloud s₂ (i.cast hcl.length_eq) h2, hg.1, hg.2]
    | atom _ => rw [h2] at hg; exact False.elim hg
  · intro i j x₁ y₁ hne hi hj
    have hgi := hcl.get i
    have hgj := hcl.get j
    rw [hi] at hgi; rw [hj] at hgj
    cases h2i : s₂.recs[i.cast hcl.length_eq] with
    | cloud _ _ => rw [h2i] at hgi; exact False.elim hgi
    | atom x₂ =>
      cases h2j : s₂.recs[j.cast hcl.length_eq] with
      | cloud _ _ => rw [h2j] at hgj; exact False.elim hgj
      | atom y₂ =>
        rw [h2i] at hgi; rw [h2j] at hgj
        dsimp [RecordClose] at hgi hgj
        have hne2 : i.cast hcl.length_eq ≠ j.cast hcl.length_eq :=
          fun heq => hne (fin_ext_val heq)
        have ham := le_terminalVal_of_atoms s₂ hne2 h2i h2j
        have hmin : min x₁ y₁ ≤ min x₂ y₂ + α := by
          rw [← min_add_add_right]; exact min_le_min hgi hgj
        linarith

/-- Factored-out reorganization matching for `StateClose` (keeps `gameVal_step_modulus_aux` fast). -/
private lemma StateClose.matchReorg {K : ℕ} {α β : ℝ} {s₁ s₂ : GameState K}
    (hcl : StateClose α β s₁ s₂) (reorg1 : ReorgMove K s₁) :
    ∃ reorg2 : ReorgMove K s₂, StateClose α β reorg1.next reorg2.next := by
  let nextRecs2 : List Record :=
    List.ofFn (fun j : Fin reorg1.next.recs.length =>
      let p2 := (reorg1.parent j).cast hcl.length_eq
      match reorg1.next.recs[j], s₂.recs[p2] with
      | .cloud _ _, .cloud x₂ r₂ => Record.cloud x₂ r₂
      | .atom _, .cloud x₂ _ => Record.atom x₂
      | .atom _, .atom x₂ => Record.atom x₂
      | .cloud _ _, .atom x₂ => Record.atom x₂)
  let nextSt2 : GameState K :=
    { recs := nextRecs2
      len_pos := by simpa [nextRecs2] using reorg1.next.len_pos
      len_le := by simpa [nextRecs2] using reorg1.next.len_le
      has_cloud := by
        obtain ⟨j, hj⟩ := reorg1.next.exists_cloud_idx
        have hvr := reorg1.valid j
        have hg := hcl.get (reorg1.parent j)
        cases h1j : reorg1.next.recs[j] with
        | cloud x₁ r₁ =>
          cases hp1 : s₁.recs[reorg1.parent j] with
          | cloud x10 r10 =>
            cases hp2 : s₂.recs[(reorg1.parent j).cast hcl.length_eq] with
            | cloud x₂ r₂ =>
              refine ⟨Record.cloud x₂ r₂, ?_, rfl⟩
              rw [List.mem_ofFn]; exact ⟨j, by simp [h1j, hp2]⟩
            | atom _ => simp [hp1, hp2, RecordClose] at hg
          | atom _ => simp [h1j, hp1] at hvr
        | atom _ => simp [h1j, Record.isCloud] at hj
      rate_nonneg := by
        intro x' s' hmem
        rw [List.mem_ofFn] at hmem
        obtain ⟨j, hj⟩ := hmem
        dsimp only at hj
        cases h1j : reorg1.next.recs[j] <;>
          cases hp2 : s₂.recs[(reorg1.parent j).cast hcl.length_eq] <;>
          simp only [h1j, hp2] at hj
        · simp only [Record.cloud.injEq] at hj
          rcases hj with ⟨_, rfl⟩
          exact s₂.rate_nonneg_of_get ((reorg1.parent j).cast hcl.length_eq) hp2
        · simp at hj
        · simp at hj
        · simp at hj }
  have hlen2 : reorg1.next.recs.length = nextSt2.recs.length := by simp [nextSt2, nextRecs2]
  let reorg2 : ReorgMove K s₂ :=
    { next := nextSt2
      parent := fun j => (reorg1.parent (j.cast hlen2.symm)).cast hcl.length_eq
      valid := fun j => by
        let j0 : Fin reorg1.next.recs.length := j.cast hlen2.symm
        have hvr := reorg1.valid j0
        have hg := hcl.get (reorg1.parent j0)
        have hget : nextSt2.recs[j] =
            match reorg1.next.recs[j0], s₂.recs[(reorg1.parent j0).cast hcl.length_eq] with
            | .cloud _ _, .cloud x₂ r₂ => Record.cloud x₂ r₂
            | .atom _, .cloud x₂ _ => Record.atom x₂
            | .atom _, .atom x₂ => Record.atom x₂
            | .cloud _ _, .atom x₂ => Record.atom x₂ := List.getElem_ofFn _
        change match nextSt2.recs[j], s₂.recs[(reorg1.parent j0).cast hcl.length_eq] with
          | .cloud x' s', .cloud x s => x' = x ∧ s' = s
          | .atom x', .cloud x _ => x' = x
          | .atom x', .atom x => x' = x
          | .cloud _ _, .atom _ => False
        rw [hget]
        cases h1j : reorg1.next.recs[j0] <;> cases hp1 : s₁.recs[reorg1.parent j0] <;>
          cases hp2 : s₂.recs[(reorg1.parent j0).cast hcl.length_eq] <;>
          simp only [h1j, hp1, hp2, RecordClose, and_self] at hvr hg ⊢
      atom_inj := fun j₁ j₂ hat heq => by
        let i₁ : Fin reorg1.next.recs.length := j₁.cast hlen2.symm
        let i₂ : Fin reorg1.next.recs.length := j₂.cast hlen2.symm
        have hg := hcl.get (reorg1.parent i₁)
        have hat2 : (s₂.recs[(reorg1.parent i₁).cast hcl.length_eq]).isCloud = false := hat
        have hat1 : (s₁.recs[reorg1.parent i₁]).isCloud = false := by
          cases hp1 : s₁.recs[reorg1.parent i₁] <;>
            cases hp2 : s₂.recs[(reorg1.parent i₁).cast hcl.length_eq]
          · rw [hp2] at hat2; simp [Record.isCloud] at hat2
          · rw [hp1, hp2] at hg; exact False.elim hg
          · rfl
          · rfl
        exact fin_ext_val (reorg1.atom_inj i₁ i₂ hat1 (fin_ext_val heq)) }
  refine ⟨reorg2, hlen2, ?_⟩
  intro j0
  have hvr := reorg1.valid j0
  have hg := hcl.get (reorg1.parent j0)
  have hget : reorg2.next.recs[j0.cast hlen2] =
      match reorg1.next.recs[j0], s₂.recs[(reorg1.parent j0).cast hcl.length_eq] with
      | .cloud _ _, .cloud x₂ r₂ => Record.cloud x₂ r₂
      | .atom _, .cloud x₂ _ => Record.atom x₂
      | .atom _, .atom x₂ => Record.atom x₂
      | .cloud _ _, .atom x₂ => Record.atom x₂ := List.getElem_ofFn _
  rw [hget]
  cases h1j : reorg1.next.recs[j0] <;> cases hp1 : s₁.recs[reorg1.parent j0] <;>
    cases hp2 : s₂.recs[(reorg1.parent j0).cast hcl.length_eq] <;>
    simp only [h1j, hp1, hp2, RecordClose] at hvr hg ⊢
  · rcases hvr with ⟨rfl, rfl⟩; exact hg
  · subst hvr; exact hg.1
  · subst hvr; exact hg

/-- Factored-out clamped update matching for `StateClose`. -/
private lemma StateClose.matchUpdate {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} (hpos : W.IsStrictlyPositive) {K : ℕ}
    {h₁ h₂ δ T α β : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 < h₂) (hδ : 0 ≤ δ) (hT : 1 ≤ T)
    (hdiff0 : |h₁ - h₂| ≤ δ) (hβ : 0 ≤ β)
    {s₁ s₂ : GameState K} (hcl : StateClose α β s₁ s₂)
    (assign2 : MinAssign X s₂)
    (upd1 : UpdateMove W K h₁ s₁ (assign2.castLen hcl.length_eq.symm)) :
    ∃ upd2 : UpdateMove W K h₂ s₂ assign2,
      upd2.Q = upd1.Q ∧
      StateClose (α + δ * W.L + T * (β + δ * W.L) + h₂ * (W.L ^ 2 / (2 * T)))
        (β + δ * W.L) upd1.next upd2.next := by
  have hL : 0 ≤ W.L := W.L_nonneg
  have hTp : 0 ≤ T := zero_le_one.trans hT
  let assign1 : MinAssign X s₁ := assign2.castLen hcl.length_eq.symm
  let b₂ : Fin upd1.next.recs.length → ℝ := fun j =>
    match s₂.recs[(upd1.parent j).cast hcl.length_eq] with
    | .cloud _ r₂ => min (upd1.spend j) (r₂ / h₂)
    | .atom _ => 0
  have hb2_cloud : ∀ (j : Fin upd1.next.recs.length) {x₂ r₂ : ℝ},
      s₂.recs[(upd1.parent j).cast hcl.length_eq] = Record.cloud x₂ r₂ →
      b₂ j = min (upd1.spend j) (r₂ / h₂) := by
    intro j x₂ r₂ hp2
    change (match s₂.recs[(upd1.parent j).cast hcl.length_eq] with
      | .cloud _ r₂ => min (upd1.spend j) (r₂ / h₂)
      | .atom _ => 0) = min (upd1.spend j) (r₂ / h₂)
    rw [hp2]
  let uRecs2 : List Record :=
    List.ofFn (fun j : Fin upd1.next.recs.length =>
      let p2 := (upd1.parent j).cast hcl.length_eq
      match s₂.recs[p2] with
      | .cloud x₂ r₂ =>
          Record.cloud (x₂ + h₂ * F_gain W (assign2.cloudDist p2) upd1.Q (b₂ j))
            (r₂ - h₂ * b₂ j)
      | .atom x₂ =>
          Record.atom (x₂ + h₂ * ∑ y : Y, upd1.Q y * Real.log (W.prob (assign2.atomInput p2) y)))
  let uSt2 : GameState K :=
    { recs := uRecs2
      len_pos := by simpa [uRecs2] using upd1.next.len_pos
      len_le := by simpa [uRecs2] using upd1.next.len_le
      has_cloud := by
        obtain ⟨j, hj⟩ := upd1.next.exists_cloud_idx
        have hvu := upd1.valid j
        have hg := hcl.get (upd1.parent j)
        cases h1j : upd1.next.recs[j] with
        | cloud x₁ r₁ =>
          cases hp1 : s₁.recs[upd1.parent j] with
          | cloud x10 r10 =>
            cases hp2 : s₂.recs[(upd1.parent j).cast hcl.length_eq] with
            | cloud x₂ r₂ =>
              refine ⟨Record.cloud (x₂ + h₂ * F_gain W (assign2.cloudDist ((upd1.parent j).cast hcl.length_eq)) upd1.Q (b₂ j))
                (r₂ - h₂ * b₂ j), ?_, rfl⟩
              rw [List.mem_ofFn]; exact ⟨j, by simp [hp2]⟩
            | atom _ => simp [hp1, hp2, RecordClose] at hg
          | atom _ => simp [h1j, hp1] at hvu
        | atom _ => simp [h1j, Record.isCloud] at hj
      rate_nonneg := by
        intro x' s' hmem
        rw [List.mem_ofFn] at hmem
        obtain ⟨j, hj⟩ := hmem
        dsimp only at hj
        cases hp2 : s₂.recs[(upd1.parent j).cast hcl.length_eq] with
        | cloud x₂ r₂ =>
          simp only [hp2, Record.cloud.injEq] at hj
          rcases hj with ⟨_, rfl⟩
          have hb2_le : b₂ j ≤ r₂ / h₂ := by
            rw [hb2_cloud j hp2]; exact min_le_right _ _
          have hmul : h₂ * b₂ j ≤ r₂ := by
            have := (le_div_iff₀ hh₂).mp hb2_le; linarith
          linarith
        | atom _ => simp [hp2] at hj }
  have hlen2 : upd1.next.recs.length = uSt2.recs.length := by simp [uSt2, uRecs2]
  let upd2 : UpdateMove W K h₂ s₂ assign2 :=
    { Q := upd1.Q
      next := uSt2
      parent := fun j => (upd1.parent (j.cast hlen2.symm)).cast hcl.length_eq
      spend := fun j => b₂ (j.cast hlen2.symm)
      valid := fun j => by
        let j0 : Fin upd1.next.recs.length := j.cast hlen2.symm
        have hvu := upd1.valid j0
        have hg := hcl.get (upd1.parent j0)
        have hget : uSt2.recs[j] =
            match s₂.recs[(upd1.parent j0).cast hcl.length_eq] with
            | .cloud x₂ r₂ =>
                Record.cloud (x₂ + h₂ * F_gain W (assign2.cloudDist ((upd1.parent j0).cast hcl.length_eq)) upd1.Q (b₂ j0))
                  (r₂ - h₂ * b₂ j0)
            | .atom x₂ =>
                Record.atom (x₂ + h₂ * ∑ y : Y, upd1.Q y * Real.log (W.prob (assign2.atomInput ((upd1.parent j0).cast hcl.length_eq)) y)) :=
          List.getElem_ofFn _
        change match uSt2.recs[j], s₂.recs[(upd1.parent j0).cast hcl.length_eq] with
          | .cloud x' s', .cloud x s =>
              0 ≤ b₂ j0 ∧ b₂ j0 ≤ W.L ∧ h₂ * b₂ j0 ≤ s ∧
              x' = x + h₂ * F_gain W (assign2.cloudDist ((upd1.parent j0).cast hcl.length_eq)) upd1.Q (b₂ j0) ∧
              s' = s - h₂ * b₂ j0
          | .atom x', .atom x =>
              x' = x + h₂ * ∑ y : Y, upd1.Q y * Real.log (W.prob (assign2.atomInput ((upd1.parent j0).cast hcl.length_eq)) y)
          | _, _ => False
        rw [hget]
        cases hp2 : s₂.recs[(upd1.parent j0).cast hcl.length_eq] with
        | cloud x₂ r₂ =>
          have hr2_nn : 0 ≤ r₂ := s₂.rate_nonneg_of_get _ hp2
          have hsp1 : 0 ≤ upd1.spend j0 ∧ upd1.spend j0 ≤ W.L := by
            cases h1j : upd1.next.recs[j0] <;> cases hp1 : s₁.recs[upd1.parent j0] <;>
              simp only [h1j, hp1, hp2, RecordClose] at hvu hg
            exact ⟨hvu.1, hvu.2.1⟩
          rw [hb2_cloud j0 hp2]
          refine ⟨le_min hsp1.1 (div_nonneg hr2_nn hh₂.le), (min_le_left _ _).trans hsp1.2,
            ?_, rfl, rfl⟩
          have hle_div : min (upd1.spend j0) (r₂ / h₂) ≤ r₂ / h₂ := min_le_right _ _
          have := (le_div_iff₀ hh₂).mp hle_div; linarith
        | atom x₂ => rfl
      atom_inj := fun j₁ j₂ hat heq => by
        let i₁ : Fin upd1.next.recs.length := j₁.cast hlen2.symm
        let i₂ : Fin upd1.next.recs.length := j₂.cast hlen2.symm
        have hg := hcl.get (upd1.parent i₁)
        have hat2 : (s₂.recs[(upd1.parent i₁).cast hcl.length_eq]).isCloud = false := hat
        have hat1 : (s₁.recs[upd1.parent i₁]).isCloud = false := by
          cases hp1 : s₁.recs[upd1.parent i₁] <;>
            cases hp2 : s₂.recs[(upd1.parent i₁).cast hcl.length_eq]
          · rw [hp2] at hat2; simp [Record.isCloud] at hat2
          · rw [hp1, hp2] at hg; exact False.elim hg
          · rfl
          · rfl
        exact fin_ext_val (upd1.atom_inj i₁ i₂ hat1 (fin_ext_val heq)) }
  refine ⟨upd2, rfl, hlen2, ?_⟩
  intro j0
  have hvu := upd1.valid j0
  have hg := hcl.get (upd1.parent j0)
  have hget : upd2.next.recs[j0.cast hlen2] =
      match s₂.recs[(upd1.parent j0).cast hcl.length_eq] with
      | .cloud x₂ r₂ =>
          Record.cloud (x₂ + h₂ * F_gain W (assign2.cloudDist ((upd1.parent j0).cast hcl.length_eq)) upd1.Q (b₂ j0))
            (r₂ - h₂ * b₂ j0)
      | .atom x₂ =>
          Record.atom (x₂ + h₂ * ∑ y : Y, upd1.Q y * Real.log (W.prob (assign2.atomInput ((upd1.parent j0).cast hcl.length_eq)) y)) :=
    List.getElem_ofFn _
  rw [hget]
  have hdiff_h : -δ ≤ h₁ - h₂ ∧ h₁ - h₂ ≤ δ := abs_le.mp hdiff0
  cases h1j : upd1.next.recs[j0] with
  | cloud x₁' r₁' =>
    cases hp1 : s₁.recs[upd1.parent j0] with
    | cloud x₁ r₁ =>
      cases hp2 : s₂.recs[(upd1.parent j0).cast hcl.length_eq] with
      | cloud x₂ r₂ =>
        simp only [h1j, hp1] at hvu
        simp only [hp1, hp2, RecordClose] at hg
        rcases hvu with ⟨hb1_nn, hb1_L, hh1b1, hx1', hr1'⟩
        have hb2_eq : b₂ j0 = min (upd1.spend j0) (r₂ / h₂) := hb2_cloud j0 hp2
        have hr2_nn : 0 ≤ r₂ := s₂.rate_nonneg_of_get _ hp2
        have hb2_nn : 0 ≤ b₂ j0 := by rw [hb2_eq]; exact le_min hb1_nn (div_nonneg hr2_nn hh₂.le)
        have hb2_le : b₂ j0 ≤ upd1.spend j0 := by rw [hb2_eq]; exact min_le_left _ _
        have hdiff_b1 : (h₂ - h₁) * upd1.spend j0 ≤ δ * W.L := by
          calc (h₂ - h₁) * upd1.spend j0
              ≤ δ * upd1.spend j0 := mul_le_mul_of_nonneg_right (by linarith [hdiff_h.1]) hb1_nn
            _ ≤ δ * W.L := mul_le_mul_of_nonneg_left hb1_L hδ
        have hr_bd : r₁' ≤ (r₂ - h₂ * b₂ j0) + (β + δ * W.L) := by
          rcases le_total (upd1.spend j0) (r₂ / h₂) with hle | hlt
          · have hb_eq : b₂ j0 = upd1.spend j0 := by rw [hb2_eq, min_eq_left hle]
            rw [hb_eq, hr1']; linarith [hg.2, hdiff_b1]
          · have hb_eq : b₂ j0 = r₂ / h₂ := by rw [hb2_eq, min_eq_right hlt]
            rw [hb_eq, mul_div_cancel₀ _ hh₂.ne', sub_self, zero_add, hr1']
            have h1 : h₁ * (r₂ / h₂) ≤ h₁ * upd1.spend j0 := mul_le_mul_of_nonneg_left hlt hh₁
            have h2 : r₂ = h₂ * (r₂ / h₂) := (mul_div_cancel₀ _ hh₂.ne').symm
            have hr2_div_L : r₂ / h₂ ≤ W.L := hlt.trans hb1_L
            have hr2_div_nn : 0 ≤ r₂ / h₂ := div_nonneg hr2_nn hh₂.le
            have hdiff_r2 : (h₂ - h₁) * (r₂ / h₂) ≤ δ * W.L := by
              calc (h₂ - h₁) * (r₂ / h₂)
                  ≤ δ * (r₂ / h₂) := mul_le_mul_of_nonneg_right (by linarith [hdiff_h.1]) hr2_div_nn
                _ ≤ δ * W.L := mul_le_mul_of_nonneg_left hr2_div_L hδ
            linarith [hg.2, h1, h2, hdiff_r2]
        have hdb_bd : h₂ * (upd1.spend j0 - b₂ j0) ≤ β + δ * W.L := by
          rcases le_total (upd1.spend j0) (r₂ / h₂) with hle | hlt
          · have hb_eq : b₂ j0 = upd1.spend j0 := by rw [hb2_eq, min_eq_left hle]
            rw [hb_eq, sub_self, mul_zero]; positivity
          · have hb_eq : b₂ j0 = r₂ / h₂ := by rw [hb2_eq, min_eq_right hlt]
            rw [hb_eq, mul_sub, mul_div_cancel₀ _ hh₂.ne']
            linarith [hg.2, hh1b1, hdiff_b1]
        have hcd_eq : assign1.cloudDist (upd1.parent j0) =
            assign2.cloudDist ((upd1.parent j0).cast hcl.length_eq) := rfl
        rw [hcd_eq] at hx1'
        set π₂ := assign2.cloudDist ((upd1.parent j0).cast hcl.length_eq)
        have hF1 := F_gain_bounds W hpos π₂ upd1.Q hb1_nn
        have hmod := F_gain_modulus W hpos π₂ upd1.Q hb2_nn hb2_le hT
        have hmod_mul := mul_le_mul_of_nonneg_left hmod hh₂.le
        have hx_bd : x₁' ≤ (x₂ + h₂ * F_gain W π₂ upd1.Q (b₂ j0)) +
            (α + δ * W.L + T * (β + δ * W.L) + h₂ * (W.L ^ 2 / (2 * T))) := by
          have hterm1 : (h₁ - h₂) * F_gain W π₂ upd1.Q (upd1.spend j0) ≤ δ * W.L := by
            calc (h₁ - h₂) * F_gain W π₂ upd1.Q (upd1.spend j0)
                = (h₂ - h₁) * (-F_gain W π₂ upd1.Q (upd1.spend j0)) := by ring
              _ ≤ δ * (-F_gain W π₂ upd1.Q (upd1.spend j0)) :=
                  mul_le_mul_of_nonneg_right (by linarith [hdiff_h.1]) (by linarith [hF1.2])
              _ ≤ δ * W.L := mul_le_mul_of_nonneg_left (by linarith [hF1.1]) hδ
          have hT_db : T * (h₂ * (upd1.spend j0 - b₂ j0)) ≤ T * (β + δ * W.L) :=
            mul_le_mul_of_nonneg_left hdb_bd hTp
          have hmod_rw : h₂ * (T * (upd1.spend j0 - b₂ j0) + W.L ^ 2 / (2 * T)) =
              T * (h₂ * (upd1.spend j0 - b₂ j0)) + h₂ * (W.L ^ 2 / (2 * T)) := by ring
          have hsplit : h₁ * F_gain W π₂ upd1.Q (upd1.spend j0) - h₂ * F_gain W π₂ upd1.Q (b₂ j0) =
              (h₁ - h₂) * F_gain W π₂ upd1.Q (upd1.spend j0) +
                h₂ * (F_gain W π₂ upd1.Q (upd1.spend j0) - F_gain W π₂ upd1.Q (b₂ j0)) := by ring
          linarith [hg.1, hx1', hmod_mul, hmod_rw, hT_db, hterm1, hsplit]
        exact ⟨hx_bd, hr_bd⟩
      | atom _ => simp [hp1, hp2, RecordClose] at hg
    | atom _ => simp [h1j, hp1] at hvu
  | atom x₁' =>
    cases hp1 : s₁.recs[upd1.parent j0] with
    | cloud _ _ => simp [h1j, hp1] at hvu
    | atom x₁ =>
      cases hp2 : s₂.recs[(upd1.parent j0).cast hcl.length_eq] with
      | cloud _ _ => simp [hp1, hp2, RecordClose] at hg
      | atom x₂ =>
        simp only [h1j, hp1] at hvu
        simp only [hp1, hp2, RecordClose] at hg
        have hai_eq : assign1.atomInput (upd1.parent j0) =
            assign2.atomInput ((upd1.parent j0).cast hcl.length_eq) := rfl
        rw [hai_eq] at hvu
        set a₂ := assign2.atomInput ((upd1.parent j0).cast hcl.length_eq)
        have hlog_lo : -W.L ≤ ∑ y : Y, upd1.Q y * Real.log (W.prob a₂ y) := by
          calc -W.L = ∑ y : Y, upd1.Q y * (-W.L) := by rw [← Finset.sum_mul, upd1.Q.sum_eq_one, one_mul]
            _ ≤ _ := Finset.sum_le_sum (fun y _ =>
                mul_le_mul_of_nonneg_left (W.neg_L_le_log (hpos _ y)) (upd1.Q.nonneg y))
        have hlog_hi : ∑ y : Y, upd1.Q y * Real.log (W.prob a₂ y) ≤ 0 :=
          Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (upd1.Q.nonneg y) (W.log_prob_le_zero _ y))
        have hterm1 : (h₁ - h₂) * ∑ y : Y, upd1.Q y * Real.log (W.prob a₂ y) ≤ δ * W.L := by
          calc (h₁ - h₂) * ∑ y : Y, upd1.Q y * Real.log (W.prob a₂ y)
              = (h₂ - h₁) * (-∑ y : Y, upd1.Q y * Real.log (W.prob a₂ y)) := by ring
            _ ≤ δ * (-∑ y : Y, upd1.Q y * Real.log (W.prob a₂ y)) :=
                mul_le_mul_of_nonneg_right (by linarith [hdiff_h.1]) (by linarith [hlog_hi])
            _ ≤ δ * W.L := mul_le_mul_of_nonneg_left (by linarith [hlog_lo]) hδ
        have hpos_extra : 0 ≤ T * (β + δ * W.L) + h₂ * (W.L ^ 2 / (2 * T)) := by positivity
        dsimp [RecordClose]
        linarith [hg, hvu, hterm1, hpos_extra]

/-- Quantitative step-size coupling across equal-length step lists (CU §3, zero compactness). -/
lemma gameVal_step_modulus_aux {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ)
    {δ T : ℝ} (hδ : 0 ≤ δ) (hT : 1 ≤ T) :
    ∀ (hs₁ hs₂ : List ℝ) (hlen : hs₁.length = hs₂.length),
      (∀ h ∈ hs₁, 0 ≤ h) → (∀ h ∈ hs₂, 0 < h) →
      (∀ i : Fin hs₁.length, |hs₁[i] - hs₂[i.cast hlen]| ≤ δ) →
      ∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β → ∀ (s₁ s₂ : GameState K), StateClose α β s₁ s₂ →
        gameVal W K hs₁ s₁ ≤ gameVal W K hs₂ s₂ +
          α + β + (hs₁.length : ℝ) * δ * (Real.log (Fintype.card Y : ℝ) + 2 * W.L) +
          T * ((hs₁.length : ℝ) * β + (hs₁.length : ℝ) ^ 2 * δ * W.L) +
          hs₂.sum * (W.L ^ 2 / (2 * T))
  | [], [], _, _, _, _, α, β, _, hβ, s₁, s₂, hcl => by
    simp only [gameVal, List.length_nil, Nat.cast_zero, zero_mul, add_zero, zero_pow two_ne_zero,
      mul_zero, List.sum_nil]
    exact terminalVal_le_of_close hβ hcl
  | [], _ :: _, hlen, _, _, _, _, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _, _, _, _, _, _, _ => by simp at hlen
  | h₁ :: t₁, h₂ :: t₂, hlen, hh1, hh2, hclose, α, β, hα, hβ, s₁, s₂, hcl => by
    have hlen' : t₁.length = t₂.length := by simpa using hlen
    have hh₁ : 0 ≤ h₁ := hh1 h₁ List.mem_cons_self
    have ht₁ : ∀ r ∈ t₁, 0 ≤ r := fun r hr => hh1 r (List.mem_cons_of_mem h₁ hr)
    have hh₂ : 0 < h₂ := hh2 h₂ List.mem_cons_self
    have ht₂ : ∀ r ∈ t₂, 0 < r := fun r hr => hh2 r (List.mem_cons_of_mem h₂ hr)
    have ht₂_nn : ∀ r ∈ t₂, 0 ≤ r := fun r hr => (ht₂ r hr).le
    have hdiff0 : |h₁ - h₂| ≤ δ := hclose ⟨0, Nat.succ_pos _⟩
    have hclose' : ∀ i : Fin t₁.length, |t₁[i] - t₂[i.cast hlen']| ≤ δ :=
      fun i => hclose ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    have hbdd1 := gameVal_step_bdd W hpos K hh₁ ht₁ s₁
    have hbdd2 := gameVal_step_bdd W hpos K hh₂.le ht₂_nn s₂
    unfold gameVal stepVal
    apply ciSup_le
    intro reorg1
    obtain ⟨reorg2, hcl_reorg⟩ := hcl.matchReorg reorg1
    set slack : ℝ :=
      α + β + ((h₁ :: t₁).length : ℝ) * δ * (Real.log (Fintype.card Y : ℝ) + 2 * W.L) +
      T * (((h₁ :: t₁).length : ℝ) * β + ((h₁ :: t₁).length : ℝ) ^ 2 * δ * W.L) +
      (h₂ :: t₂).sum * (W.L ^ 2 / (2 * T))
    have hsup2 : (⨅ assign2 : MinAssign X reorg2.next,
          ⨆ upd2 : UpdateMove W K h₂ reorg2.next assign2,
            h₂ * entropy upd2.Q + gameVal W K t₂ upd2.next) ≤
        ⨆ r2 : ReorgMove K s₂, ⨅ assign2 : MinAssign X r2.next,
          ⨆ upd2 : UpdateMove W K h₂ r2.next assign2,
            h₂ * entropy upd2.Q + gameVal W K t₂ upd2.next :=
      le_ciSup hbdd2.2.2 reorg2
    have hgoal : (⨅ assign1 : MinAssign X reorg1.next,
          ⨆ upd1 : UpdateMove W K h₁ reorg1.next assign1,
            h₁ * entropy upd1.Q + gameVal W K t₁ upd1.next) ≤
        (⨅ assign2 : MinAssign X reorg2.next,
          ⨆ upd2 : UpdateMove W K h₂ reorg2.next assign2,
            h₂ * entropy upd2.Q + gameVal W K t₂ upd2.next) + slack := by
      rw [← sub_le_iff_le_add]
      apply le_ciInf
      intro assign2
      rw [sub_le_iff_le_add]
      let assign1 : MinAssign X reorg1.next := assign2.castLen hcl_reorg.length_eq.symm
      refine (ciInf_le (hbdd1.2.1 reorg1) assign1).trans ?_
      apply ciSup_le
      intro upd1
      obtain ⟨upd2, hupd2_Q, hcl_upd⟩ :=
        hcl_reorg.matchUpdate hpos hh₁ hh₂ hδ hT hdiff0 hβ assign2 upd1
      have hL : 0 ≤ W.L := W.L_nonneg
      have hTp : 0 ≤ T := zero_le_one.trans hT
      let α' : ℝ := α + δ * W.L + T * (β + δ * W.L) + h₂ * (W.L ^ 2 / (2 * T))
      let β' : ℝ := β + δ * W.L
      have hα' : 0 ≤ α' := by dsimp [α']; positivity
      have hβ' : 0 ≤ β' := by dsimp [β']; positivity
      have hih := gameVal_step_modulus_aux W hpos K hδ hT t₁ t₂ hlen' ht₁ ht₂ hclose' hα' hβ'
        upd1.next upd2.next hcl_upd
      have hle_u2 := le_ciSup (hbdd2.1 reorg2 assign2) upd2
      rw [hupd2_Q] at hle_u2
      have hent_diff : (h₁ - h₂) * entropy upd1.Q ≤ δ * Real.log (Fintype.card Y : ℝ) := by
        have hdiff_h := (abs_le.mp hdiff0).2
        have h1 := entropy_nonneg upd1.Q
        have h2 := entropy_le_log_card upd1.Q
        have hlog_nn : 0 ≤ Real.log (Fintype.card Y : ℝ) :=
          Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
        nlinarith
      have hquad : ((t₁.length : ℝ) ^ 2 + (t₁.length : ℝ) + 1) ≤ ((t₁.length : ℝ) + 1) ^ 2 := by
        have hk : (0 : ℝ) ≤ (t₁.length : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hT_nonneg : 0 ≤ T * δ * W.L := by positivity
      dsimp [slack, α', β'] at hih ⊢
      push_cast
      have hT_term :
          T * (β + δ * W.L) + T * ((t₁.length : ℝ) * (β + δ * W.L) + (t₁.length : ℝ) ^ 2 * δ * W.L) ≤
          T * (((t₁.length : ℝ) + 1) * β + ((t₁.length : ℝ) + 1) ^ 2 * δ * W.L) := by
        have hL1 : T * (β + δ * W.L) + T * ((t₁.length : ℝ) * (β + δ * W.L) + (t₁.length : ℝ) ^ 2 * δ * W.L) =
            T * (((t₁.length : ℝ) + 1) * β) + (T * δ * W.L) * ((t₁.length : ℝ) ^ 2 + (t₁.length : ℝ) + 1) := by ring
        have hR1 : T * (((t₁.length : ℝ) + 1) * β + ((t₁.length : ℝ) + 1) ^ 2 * δ * W.L) =
            T * (((t₁.length : ℝ) + 1) * β) + (T * δ * W.L) * ((t₁.length : ℝ) + 1) ^ 2 := by ring
        rw [hL1, hR1]
        nlinarith [mul_le_mul_of_nonneg_left hquad hT_nonneg]
      linarith
    linarith

/-- **CU §3 Quantitative Step-Size Coupling**: bounds `gameVal W K hs₁ st - gameVal W K hs₂ st`
    explicitly in terms of `δ = max_i |hs₁[i] - hs₂[i]|` and free smoothing parameter `T ≥ 1`. -/
theorem gameVal_step_modulus {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ)
    {hs₁ hs₂ : List ℝ} (hlen : hs₁.length = hs₂.length)
    (hh1 : ∀ h ∈ hs₁, 0 ≤ h) (hh2 : ∀ h ∈ hs₂, 0 < h)
    {δ T : ℝ} (hδ : 0 ≤ δ) (hT : 1 ≤ T)
    (hclose : ∀ i : Fin hs₁.length, |hs₁[i] - hs₂[i.cast hlen]| ≤ δ)
    (st : GameState K) :
    gameVal W K hs₁ st ≤ gameVal W K hs₂ st +
      (hs₁.length : ℝ) * δ * (Real.log (Fintype.card Y : ℝ) + 2 * W.L) +
      T * (hs₁.length : ℝ) ^ 2 * δ * W.L +
      hs₂.sum * (W.L ^ 2 / (2 * T)) := by
  have h := gameVal_step_modulus_aux W hpos K hδ hT hs₁ hs₂ hlen hh1 hh2 hclose le_rfl le_rfl st st
    (StateClose.refl le_rfl le_rfl st)
  linarith

/-- Partitioning `n ≥ D ≥ 1` uniform steps of length `1/n` into `D` blocks at cutpoints `⌊j n / D⌋`
    gives the asymptotic refinement inequality required by `RateChecks.Records.mesh_value`. -/
lemma V_KD_refine_eventually {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R)
    (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop,
      V_KD W K (n + 1) hK R hR ≤ V_KD W K (d + 1) hK R hR + W.L / ((d : ℝ) + 1) + t := by
  let D : ℕ := d + 1
  have hD : 0 < D := Nat.succ_pos d
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  let T : ℝ := max 1 (W.L ^ 2 / t)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hTp : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hT_err : W.L ^ 2 / (2 * T) ≤ t / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : W.L ^ 2 / t ≤ T := le_max_right _ _
    have h2 : W.L ^ 2 ≤ T * t := (div_le_iff₀ ht).mp h1
    linarith
  let A : ℝ := W.L + (D : ℝ) * (Real.log (Fintype.card Y : ℝ) + 2 * W.L) +
    T * (D : ℝ) ^ 2 * W.L
  have hA_nn : 0 ≤ A := by
    have hlog : 0 ≤ Real.log (Fintype.card Y : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
    have hL := W.L_nonneg
    dsimp [A]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * A / t)
  rw [Filter.eventually_atTop]
  refine ⟨max D N₀, ?_⟩
  intro n hn
  let N : ℕ := n + 1
  have hND : D ≤ N := by have := (le_max_left D N₀).trans hn; omega
  have hN_pos : 0 < N := lt_of_lt_of_le hD hND
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  -- Build the `D` blocks of lengths `m j = (j + 1) * N / D - j * N / D`.
  let cut : ℕ → ℕ := fun j => j * N / D
  let m : Fin D → ℕ := fun j => cut (j.1 + 1) - cut j.1
  have hcut_step : ∀ j : Fin D, cut j.1 + 1 ≤ cut (j.1 + 1) := by
    intro j
    dsimp [cut]
    have h1 : j.1 * N + D ≤ (j.1 + 1) * N := by
      have : (j.1 + 1) * N = j.1 * N + N := by ring
      omega
    have h2 := Nat.div_le_div_right (c := D) h1
    rw [Nat.add_div_right _ hD] at h2
    exact h2
  have hm_pos : ∀ j : Fin D, 1 ≤ m j := fun j => by dsimp [m]; have := hcut_step j; omega
  have hm_sum : (List.ofFn m).sum = N := by
    have htelesc : ∀ k : ℕ, k ≤ D → (∑ j : Fin k, (cut (j.1 + 1) - cut j.1)) = cut k := by
      intro k hk
      induction k with
      | zero => simp [cut]
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hk)]
        have hstep : cut k ≤ cut (k + 1) := by
          have h := hcut_step ⟨k, hk⟩
          dsimp only at h
          omega
        omega
    have hsum_fn : (List.ofFn m).sum = ∑ j : Fin D, m j := by
      rw [List.sum_ofFn]
    rw [hsum_fn, htelesc D le_rfl]
    dsimp [cut]
    exact Nat.mul_div_cancel_left N hD
  let subs : List (List ℝ) :=
    List.ofFn (fun j : Fin D => List.replicate (m j) ((1 : ℝ) / (N : ℝ)))
  have hflat : subs.flatten = List.replicate N ((1 : ℝ) / (N : ℝ)) := by
    have hlen : subs.flatten.length = N := by
      rw [List.length_flatten]
      have hmap : subs.map List.length = List.ofFn m := by
        dsimp [subs]
        rw [List.map_ofFn]
        congr 1; funext j; simp
      rw [hmap, hm_sum]
    apply List.ext_getElem
    · simp [hlen]
    · intro idx h1 h2
      rw [List.getElem_replicate]
      have hmem : subs.flatten[idx]'h1 ∈ subs.flatten := List.getElem_mem h1
      obtain ⟨blk, hblk, hval⟩ := List.mem_flatten.mp hmem
      rw [List.mem_ofFn] at hblk
      obtain ⟨j, rfl⟩ := hblk
      exact (List.mem_replicate.mp hval).2
  have hm_close : ∀ j : Fin D, |(m j : ℝ) / (N : ℝ) - 1 / (D : ℝ)| ≤ 1 / (N : ℝ) := by
    intro j
    have hlo1 : (j.1 * N : ℝ) - (D : ℝ) < (cut j.1 : ℝ) * (D : ℝ) := by
      have hdiv := Nat.div_add_mod (j.1 * N) D
      have hmod : (j.1 * N) % D < D := Nat.mod_lt _ hD
      have h1 : (D : ℝ) * (cut j.1 : ℝ) + ((j.1 * N % D : ℕ) : ℝ) = ((j.1 * N : ℕ) : ℝ) := by
        exact_mod_cast hdiv
      have h2 : ((j.1 * N % D : ℕ) : ℝ) < (D : ℝ) := Nat.cast_lt.mpr hmod
      have h3 : ((j.1 * N : ℕ) : ℝ) = (j.1 : ℝ) * (N : ℝ) := by push_cast; ring
      linarith
    have hhi1 : (cut j.1 : ℝ) * (D : ℝ) ≤ (j.1 : ℝ) * (N : ℝ) := by
      have h := Nat.div_mul_le_self (j.1 * N) D
      have h' : ((cut j.1 * D : ℕ) : ℝ) ≤ ((j.1 * N : ℕ) : ℝ) := Nat.cast_le.mpr h
      push_cast at h'; exact h'
    have hlo2 : (((j.1 + 1 : ℕ) : ℝ) * (N : ℝ)) - (D : ℝ) < (cut (j.1 + 1) : ℝ) * (D : ℝ) := by
      have hdiv := Nat.div_add_mod ((j.1 + 1) * N) D
      have hmod : ((j.1 + 1) * N) % D < D := Nat.mod_lt _ hD
      have h1 : (D : ℝ) * (cut (j.1 + 1) : ℝ) + ((((j.1 + 1) * N % D : ℕ)) : ℝ) =
          (((j.1 + 1) * N : ℕ) : ℝ) := by exact_mod_cast hdiv
      have h2 : ((((j.1 + 1) * N % D : ℕ)) : ℝ) < (D : ℝ) := Nat.cast_lt.mpr hmod
      have h3 : (((j.1 + 1) * N : ℕ) : ℝ) = ((j.1 + 1 : ℕ) : ℝ) * (N : ℝ) := by push_cast; ring
      linarith
    have hhi2 : (cut (j.1 + 1) : ℝ) * (D : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) * (N : ℝ) := by
      have h := Nat.div_mul_le_self ((j.1 + 1) * N) D
      have h' : ((cut (j.1 + 1) * D : ℕ) : ℝ) ≤ (((j.1 + 1) * N : ℕ) : ℝ) := Nat.cast_le.mpr h
      simpa [Nat.cast_mul] using h'
    have hmj_cast : (m j : ℝ) = (cut (j.1 + 1) : ℝ) - (cut j.1 : ℝ) := by
      dsimp [m]
      have hle : cut j.1 ≤ cut (j.1 + 1) := by have := hcut_step j; omega
      exact Nat.cast_sub hle
    have hmul_lo : (N : ℝ) - (D : ℝ) < (m j : ℝ) * (D : ℝ) := by
      rw [hmj_cast, sub_mul]; push_cast at hlo2; linarith
    have hmul_hi : (m j : ℝ) * (D : ℝ) < (N : ℝ) + (D : ℝ) := by
      rw [hmj_cast, sub_mul]; push_cast at hhi2; linarith
    rw [abs_le]
    have hNDpos : 0 < (N : ℝ) * (D : ℝ) := mul_pos hNR hDR
    have hdiff_eq : (m j : ℝ) / (N : ℝ) - 1 / (D : ℝ) =
        ((m j : ℝ) * (D : ℝ) - (N : ℝ)) / ((N : ℝ) * (D : ℝ)) := by
      field_simp [hNR.ne', hDR.ne']
    rw [hdiff_eq]
    constructor
    · rw [show -(1 / (N : ℝ)) = (-(D : ℝ)) / ((N : ℝ) * (D : ℝ)) by field_simp [hNR.ne', hDR.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hNDpos.le
    · rw [show 1 / (N : ℝ) = (D : ℝ) / ((N : ℝ) * (D : ℝ)) by field_simp [hNR.ne', hDR.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hNDpos.le
  have hsubs_ok : ∀ blk ∈ subs, blk ≠ [] ∧ 0 < blk.sum ∧
      blk.sum ≤ 1 / (D : ℝ) + 1 / (N : ℝ) ∧ ∀ r ∈ blk, 0 ≤ r := by
    intro blk hblk
    rw [List.mem_ofFn] at hblk
    obtain ⟨j, rfl⟩ := hblk
    have hmj := hm_pos j
    have hsum_blk : (List.replicate (m j) ((1 : ℝ) / (N : ℝ))).sum = (m j : ℝ) / (N : ℝ) := by
      rw [List.sum_replicate, nsmul_eq_mul, mul_one_div]
    refine ⟨by intro heq; have := congr_arg List.length heq; simp at this; omega, ?_, ?_, ?_⟩
    · rw [hsum_blk]; exact div_pos (Nat.cast_pos.mpr (by omega)) hNR
    · rw [hsum_blk]; linarith [(abs_le.mp (hm_close j)).2]
    · intro r hr; rw [(List.mem_replicate.mp hr).2]; positivity
  -- Step 1: CU §2 refinement inequality
  have href := gameVal_refine_le W hpos K (M := 1 / (D : ℝ) + 1 / (N : ℝ)) (by positivity)
    subs hsubs_ok (initState K hK R hR)
  rw [hflat] at href
  -- Step 2: CU §3 step-size coupling between `subs.map List.sum` and `List.replicate D (1 / D)`
  let hs₁ := subs.map List.sum
  let hs₂ := List.replicate D ((1 : ℝ) / (D : ℝ))
  have hhs1_len : hs₁.length = D := by
    dsimp [hs₁, subs]; rw [List.length_map, List.length_ofFn]
  have hlen12 : hs₁.length = hs₂.length := by rw [hhs1_len, List.length_replicate]
  have hhs1_nn : ∀ r ∈ hs₁, 0 ≤ r := by
    intro r hr
    obtain ⟨blk, hblk, rfl⟩ := List.mem_map.mp hr
    exact (hsubs_ok blk hblk).2.1.le
  have hhs2_pos : ∀ r ∈ hs₂, 0 < r := by
    intro r hr; rw [(List.mem_replicate.mp hr).2]; positivity
  have hclose12 : ∀ i : Fin hs₁.length, |hs₁[i] - hs₂[i.cast hlen12]| ≤ 1 / (N : ℝ) := by
    intro i
    let j : Fin D := ⟨i.1, hhs1_len ▸ i.2⟩
    have h1 : hs₁[i] = (m j : ℝ) / (N : ℝ) := by
      have hget1 : hs₁[i.1]'i.2 = (subs[i.1]'(by rw [List.length_ofFn]; exact j.2)).sum :=
        List.getElem_map _
      have hget2 : subs[i.1]'(by rw [List.length_ofFn]; exact j.2) =
          List.replicate (m j) ((1 : ℝ) / (N : ℝ)) := List.getElem_ofFn _
      change hs₁[i.1]'i.2 = _
      rw [hget1, hget2, List.sum_replicate, nsmul_eq_mul, mul_one_div]
    have h2 : hs₂[i.cast hlen12] = 1 / (D : ℝ) := List.getElem_replicate _
    rw [h1, h2]
    exact hm_close j
  have hmod := gameVal_step_modulus W hpos K hlen12 hhs1_nn hhs2_pos
    (δ := 1 / (N : ℝ)) (T := T) (by positivity) hT1 hclose12 (initState K hK R hR)
  have hlen1 : (hs₁.length : ℝ) = (D : ℝ) := by exact_mod_cast hhs1_len
  have hsum2 : hs₂.sum = 1 := by
    simp only [hs₂, List.sum_replicate, nsmul_eq_mul]
    exact mul_one_div_cancel hDR.ne'
  rw [hlen1, hsum2, one_mul] at hmod
  -- Step 3: combine error terms `A / N + W.L^2 / (2 * T) ≤ t`
  have hAN : A / (N : ℝ) ≤ t / 2 := by
    have hNgt : 2 * A / t < (N : ℝ) := by
      have h1 : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right D N₀).trans hn)
      have h2 : (n : ℝ) < (N : ℝ) := by dsimp [N]; push_cast; linarith
      linarith
    rw [div_le_iff₀ hNR]
    have h3 : 2 * A < (N : ℝ) * t := (div_lt_iff₀ ht).mp hNgt
    linarith
  have hcomb : W.L * (1 / (D : ℝ) + 1 / (N : ℝ)) +
      (D : ℝ) * (1 / (N : ℝ)) * (Real.log (Fintype.card Y : ℝ) + 2 * W.L) +
      T * (D : ℝ) ^ 2 * (1 / (N : ℝ)) * W.L = W.L / (D : ℝ) + A / (N : ℝ) := by
    dsimp [A]; ring
  have hD_cast : ((d : ℝ) + 1) = (D : ℝ) := by dsimp [D]; push_cast; rfl
  unfold V_KD
  rw [hD_cast]
  change gameVal W K (List.replicate N ((1 : ℝ) / (N : ℝ))) (initState K hK R hR) ≤
    gameVal W K hs₂ (initState K hK R hR) + W.L / (D : ℝ) + t
  linarith

/-- Convergence of `d ↦ V_KD W K (d + 1) hK R hR` to `v_K W K hK R hR` via `RateChecks.Records.mesh_value`. -/
theorem tendsto_V_KD_succ_v_K {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun d : ℕ => V_KD W K (d + 1) hK R hR) atTop (𝓝 (v_K W K hK R hR)) := by
  have he : Tendsto (fun d : ℕ => W.L / ((d : ℝ) + 1)) atTop (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro x hx
      filter_upwards with d
      exact lt_of_lt_of_le hx (div_nonneg W.L_nonneg (by positivity))
    · intro y hy
      obtain ⟨N, hN⟩ := exists_nat_gt (W.L / y)
      rw [Filter.eventually_atTop]
      refine ⟨N, ?_⟩
      intro d hd
      have hdp : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hdp]
      have h1 : W.L < (N : ℝ) * y := (div_lt_iff₀ hy).mp hN
      have h2 : (N : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      nlinarith
  have hb : ∀ d : ℕ, -W.L ≤ V_KD W K (d + 1) hK R hR + W.L / ((d : ℝ) + 1) := by
    intro d
    have h1 := (V_KD_bounds_tight W hpos K (d + 1) hK R hR).1
    have h2 : 0 ≤ W.L / ((d : ℝ) + 1) := div_nonneg W.L_nonneg (by positivity)
    linarith
  exact RateChecks.Records.mesh_value hb he
    (fun d _ ht => V_KD_refine_eventually W hpos K hK R hR d ht)

/-- **CU §3 Mesh Limit (`tendsto_V_KD_v_K`)**:
    `V_KD W K D R → v_K W K R` as `D → ∞`. -/
theorem tendsto_V_KD_v_K {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun D : ℕ => V_KD W K D hK R hR) atTop (𝓝 (v_K W K hK R hR)) :=
  (Filter.tendsto_add_atTop_iff_nat 1).mp (tendsto_V_KD_succ_v_K W hpos K hK R hR)

/-- Bounds `-W.L ≤ v_K W K hK R hR ≤ R`. -/
theorem v_K_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R) :
    -W.L ≤ v_K W K hK R hR ∧ v_K W K hK R hR ≤ R := by
  have ht := tendsto_V_KD_v_K W hpos K hK R hR
  exact ⟨ge_of_tendsto ht (Eventually.of_forall (fun D => (V_KD_bounds_tight W hpos K D hK R hR).1)),
    le_of_tendsto ht (Eventually.of_forall (fun D => (V_KD_bounds_tight W hpos K D hK R hR).2))⟩

/-- Capacity monotonicity of the inner limit: `K₁ ≤ K₂ → v_K W K₁ R ≤ v_K W K₂ R`. -/
theorem v_K_mono_K {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hle : K₁ ≤ K₂)
    (R : ℝ) (hR : 0 ≤ R) :
    v_K W K₁ hK₁ R hR ≤ v_K W K₂ (hK₁.trans hle) R hR :=
  le_of_tendsto_of_tendsto (tendsto_V_KD_v_K W hpos K₁ hK₁ R hR)
    (tendsto_V_KD_v_K W hpos K₂ (hK₁.trans hle) R hR)
    (Eventually.of_forall (fun D => V_KD_mono_K W hpos hK₁ hle D R hR))

end FeedbackDMC.TrackA

import AdS5CFT4.Localization.WallHiggsFIImage
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.Matrix

/-! The actual finite-dimensional fixed flavor complex-moment-map fiber
is closed, and the Euclidean sum of all arrow entry norms attains its
minimum on every nonempty such fiber. This is the geometric input for
the independent real-moment-map variational argument. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix

abbrev Edge (N : ℕ) := Σ k : Fin N,
  (Fin (k.val+1) × Fin k.val) ⊕ (Fin k.val × Fin (k.val+1))

abbrev State (N : ℕ) := EuclideanSpace ℂ (Edge N)

noncomputable def inflate {N : ℕ} (x : State N) : Quiver :=
  ⟨fun k i j => if h:k<N then x ⟨⟨k,h⟩, Sum.inl (i,j)⟩ else 0,
   fun k i j => if h:k<N then x ⟨⟨k,h⟩, Sum.inr (i,j)⟩ else 0⟩

noncomputable def deflate (N : ℕ) (Q : Quiver) : State N :=
  WithLp.toLp 2 (fun e => match e with
      | ⟨k,Sum.inl (i,j)⟩ => Q.up k.val i j
      | ⟨k,Sum.inr (i,j)⟩ => Q.down k.val i j)

theorem inflate_up_deflate {N k : ℕ} (Q : Quiver) (h : k<N) :
    (inflate (deflate N Q)).up k = Q.up k := by
  ext i j
  simp [inflate,deflate,h]

theorem inflate_down_deflate {N k : ℕ} (Q : Quiver) (h : k<N) :
    (inflate (deflate N Q)).down k = Q.down k := by
  ext i j
  simp [inflate,deflate,h]

theorem inflate_moment_deflate {N k : ℕ} (Q : Quiver) (h : k≤N) :
    moment (inflate (deflate N Q)) k = moment Q k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [moment]
    rw [inflate_up_deflate Q (by omega),inflate_down_deflate Q (by omega)]

theorem deflate_fiFlat {N : ℕ} {Q : Quiver} {ζ : ℕ → ℂ} (h : fiFlat Q ζ N) :
    fiFlat (inflate (deflate N Q)) ζ N := by
  intro k hk
  rw [inflate_up_deflate Q hk,inflate_down_deflate Q hk,
    inflate_moment_deflate Q hk.le]
  exact h k hk

def fiber (ζ : ℕ → ℂ) (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : Set (State N) :=
  {x | fiFlat (inflate x) ζ N ∧ moment (inflate x) N=M}

theorem fiber_nonempty {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} {ζ : ℕ → ℂ}
    (h : M.charpoly=fiPoly ζ N) : (fiber ζ N M).Nonempty := by
  obtain ⟨Q,hQ,hM⟩ := fi_converse ζ N M h
  exact ⟨deflate N Q,deflate_fiFlat hQ,(inflate_moment_deflate Q le_rfl).trans hM⟩

theorem continuous_up (N k : ℕ) :
    Continuous (fun x : State N => (inflate x).up k) := by
  apply continuous_matrix
  intro i j
  by_cases h:k<N
  · simpa [inflate,h] using (PiLp.continuous_apply (p:=2) (β:=fun _ : Edge N => ℂ)
      ⟨(⟨k,h⟩ : Fin N), Sum.inl (i,j)⟩)
  · simp [inflate,h]
    exact continuous_const

theorem continuous_down (N k : ℕ) :
    Continuous (fun x : State N => (inflate x).down k) := by
  apply continuous_matrix
  intro i j
  by_cases h:k<N
  · simpa [inflate,h] using (PiLp.continuous_apply (p:=2) (β:=fun _ : Edge N => ℂ)
      ⟨(⟨k,h⟩ : Fin N), Sum.inr (i,j)⟩)
  · simp [inflate,h]
    exact continuous_const

theorem continuous_rect_mul {N : ℕ} {a b c : Type*} [Fintype b]
    {A : State N → Matrix a b ℂ} {B : State N → Matrix b c ℂ}
    (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x => A x * B x) := by
  apply continuous_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum _ (fun k hk =>
    ((continuous_apply k).comp ((continuous_apply i).comp hA)).mul
      ((continuous_apply j).comp ((continuous_apply k).comp hB)))

theorem continuous_moment (N k : ℕ) :
    Continuous (fun x : State N => moment (inflate x) k) := by
  cases k with
  | zero => exact continuous_const
  | succ k => exact continuous_rect_mul (continuous_up N k) (continuous_down N k)

theorem fiber_closed (ζ : ℕ → ℂ) (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    IsClosed (fiber ζ N M) := by
  have he : ∀ k : ℕ, IsClosed {x : State N | (inflate x).down k * (inflate x).up k =
        moment (inflate x) k + Matrix.scalar (Fin k) (ζ k)} :=
    fun k => isClosed_eq (continuous_rect_mul (continuous_down N k) (continuous_up N k))
      ((continuous_moment N k).add continuous_const)
  have hs : fiber ζ N M =
      (⋂ (k : ℕ) (_ : k < N), {x : State N | (inflate x).down k * (inflate x).up k =
        moment (inflate x) k + Matrix.scalar (Fin k) (ζ k)}) ∩
      {x : State N | moment (inflate x) N = M} := by
    ext x; simp [fiber,fiFlat]
  rw [hs]
  exact (isClosed_iInter (fun k => isClosed_iInter (fun _ => he k))).inter
    (isClosed_eq (continuous_moment N N) continuous_const)

theorem fiber_minimizer {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} {ζ : ℕ → ℂ}
    (h : (fiber ζ N M).Nonempty) :
    ∃ x ∈ fiber ζ N M, ∀ y ∈ fiber ζ N M, ‖x‖^2 ≤ ‖y‖^2 := by
  obtain ⟨x₀,h₀⟩ := h
  let K := Metric.closedBall (0 : State N) ‖x₀‖ ∩ fiber ζ N M
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (fiber_closed ζ N M)
  have hn : K.Nonempty := ⟨x₀, by simp [K,h₀]⟩
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hn continuous_norm.continuousOn
  refine ⟨x,hx.2,?_⟩
  intro y hy
  have H : ‖x‖≤‖y‖ := by
    by_cases hyb : ‖y‖≤‖x₀‖
    · exact hmin ⟨by simpa using hyb,hy⟩
    · exact le_trans (by simpa using hx.1) (le_of_not_ge hyb)
  exact pow_le_pow_left₀ (norm_nonneg _) H _

#print axioms fiber_minimizer
end AdS5CFT4.Localization.WallHiggs

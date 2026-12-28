import AdS5CFT4.Perturbative.OneLoopPositive

/-! # The finite-N F-term ideal is exactly the Gram-orthogonal obstruction

This concerns the one-loop holomorphic two-scalar sector. It classifies the
zero-anomalous representatives by a genuine finite polynomial ideal and the
measured Gaussian inner product, with all finite-N trace relations imposed
by evaluating in actual matrix entries. It does not say that every zero mode
is protected to higher loops or solve the entire quantum chiral ring. -/
namespace AdS5CFT4.Perturbative
open AdS5CFT4.Protected.Gaussian (inner inner_coeff inner_self_zero_iff)
open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def fTermIdeal : Ideal (Pol ι ℂ) :=
  Ideal.span (Set.range (fun x : ι × ι => colorPair x.1 x.2))

/-- One-loop harmonic iff orthogonal to every polynomial multiple of the actual
matrix commutator equations, not merely orthogonal to their individual entries. -/
theorem oneLoop_kernel_iff_fTermOrthogonal (p : Pol ι ℂ) :
    oneLoop p = 0 ↔ ∀ q ∈ fTermIdeal, inner q p = 0 := by
  rw [oneLoop_kernel]
  constructor
  · intro hp q hq
    have H (k : Pol ι ℂ) (hk : k ∈ fTermIdeal) :
        ∀ a : Pol ι ℂ, inner (a*k) p = 0 := by
      induction hk using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨i,j⟩,rfl⟩ := hx
        intro a
        rw [mul_comm,adjoint_color_pair,hp]
        simp [inner_coeff]
      | zero => intro a; simp [inner_coeff]
      | add x y _ _ hx hy =>
        intro a
        rw [mul_add,BargmannTransport.inner_add_left,hx,hy,add_zero]
      | smul r x _ hx =>
        intro a
        simpa only [smul_eq_mul,mul_assoc] using hx (a*r)
    simpa using H q hq 1
  · intro hp i j
    apply (inner_self_zero_iff _).mp
    rw [←adjoint_color_pair]
    apply hp
    have h : colorPair i j ∈ fTermIdeal (ι:=ι) := Ideal.subset_span ⟨(i,j),rfl⟩
    exact Ideal.mul_mem_right _ _ h

end AdS5CFT4.Perturbative
#print axioms AdS5CFT4.Perturbative.oneLoop_kernel_iff_fTermOrthogonal

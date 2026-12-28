import AdS5CFT4.Perturbative.HolomorphicTracelessProjection
import AdS5CFT4.Perturbative.HolomorphicGaugeInvariant
/-! # Actual restricted one-loop Hamiltonian on trace-free coordinates

The adjoint of multiplication by a trace-free F-commutator is exactly
the restriction of its old Cartesian differential operator, not an
assumed independent Wick matrix. This follows from orthogonality of the
true projection for every polynomial and the already proved pair
adjoint. Hence no center mode can couple to the interacting vertex.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.HolomorphicTraceless
open MvPolynomial Finset
open HolomorphicFterm
open AdS5CFT4.Protected.Gaussian (inner inner_self_zero_iff)
open BargmannTransport
variable {F ι : Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem low_projection (e : Gen F ι) (p : Poly F ι) :
    low e (P p)=P (low e p) := by
  have E (r : Poly F ι) : inner r (low e (P p))=inner r (P (low e p)) := by
    rw [←actual_adjoint_pair,←self_adjoint,map_mul,proj_gen,actual_adjoint_pair,self_adjoint]
  let d := low e (P p)-P (low e p)
  have h : inner d d=0 := by
    change inner d (low e (P p)-P (low e p))=0
    rw [BargmannTransport.inner_sub_right,E,sub_self]
  exact sub_eq_zero.mp ((inner_self_zero_iff d).mp h)

theorem H_projection (p : Poly F ι) : H (P p)=P (H p) := by
  simp only [H,map_sum,map_mul,proj_gen,low_projection]

abbrev Slice (F ι : Type*) [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι] [Nonempty ι] :=
  (P : Poly F ι→ₐ[ℂ] Poly F ι).range

theorem slice_fixed (p : Slice F ι) : P p.val=p.val := by
  obtain ⟨q,h⟩ := p.property
  change P q=p.val at h
  rw [←h,proj_idempotent]

def projected (p : Poly F ι) : Slice F ι := P.rangeRestrict p

def fixedGen (e : Gen F ι) : Slice F ι :=
  ⟨gen e,⟨gen e,proj_gen e⟩⟩

def lowSU (e : Gen F ι) (p : Slice F ι) : Slice F ι :=
  ⟨low e p.val,⟨low e p.val,by change P (low e p.val)=low e p.val;rw [←low_projection,slice_fixed]⟩⟩

def HSU (p : Slice F ι) : Slice F ι :=
  ⟨H p.val,⟨H p.val,by change P (H p.val)=H p.val;rw [←H_projection,slice_fixed]⟩⟩

theorem actual_restricted_H (p : Slice F ι) :
    HSU p=∑ e : Gen F ι,fixedGen e*lowSU e p := by
  apply Subtype.ext
  change H p.val=↑(∑ e : Gen F ι,fixedGen e*lowSU e p)
  simp [H,fixedGen,lowSU]

def innerSU (p q : Slice F ι) : ℂ := inner p.val q.val

theorem actual_SU_pair (e : Gen F ι) (p q : Slice F ι) :
    innerSU (fixedGen e*p) q=innerSU p (lowSU e q) :=
  actual_adjoint_pair e p.val q.val

theorem actual_SU_Hermitian (p q : Slice F ι) :
    innerSU (HSU p) q=innerSU p (HSU q) :=
  actual_hermitian p.val q.val

theorem actual_SU_positive (p : Slice F ι) : 0≤(innerSU (HSU p) p).re := by
  change 0≤(inner (H p.val) p.val).re
  rw [actual_gram,Complex.re_sum]
  exact Finset.sum_nonneg (fun _ _=>gaussian_nonneg _)

theorem actual_SU_kernel (p : Slice F ι) :
    HSU p=0↔∀ e : Gen F ι,lowSU e p=0 := by
  constructor
  · intro h e
    apply Subtype.ext
    exact (actual_kernel p.val).mp (congrArg Subtype.val h) e
  · intro h
    apply Subtype.ext
    exact (actual_kernel p.val).mpr (fun e=>congrArg Subtype.val (h e))

#print axioms H_projection
#print axioms actual_restricted_H
#print axioms actual_SU_pair
#print axioms actual_SU_Hermitian
#print axioms actual_SU_positive
#print axioms actual_SU_kernel
end AdS5CFT4.Perturbative.HolomorphicTraceless

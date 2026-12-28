import AdS5CFT4.Localization.MassLocalEvenJet
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! # Exact finite-dimensional mass jets of the moving orthogonal norm
The lower-charge Gram matrix is a true massive expectation matrix.
If an original polynomial is already sphere-normal-ordered at m=0,
its overlap vector with the lower-charge basis has both value and
first derivative zero. The inverse-Gram subtraction then has zero
second derivative. No frozen-coefficient assumption is required.
-/
noncomputable section
open Real Finset Filter Matrix
open scoped Topology Matrix
namespace AdS5CFT4.Localization.MassLocal

variable{ι:Type*}[Fintype ι][DecidableEq ι]

theorem det_hasJet(A:ℝ→Matrix ι ι ℝ)(H:∀i j,HasJet (fun m↦A m i j)):
    HasJet (fun m↦(A m).det):=by
  simp_rw [Matrix.det_apply']
  apply hasJet_sum
  intro p _
  apply hasJet_mul (⟨0,jet_constant _⟩)
  exact hasJet_prod _ _ (fun i _↦H (p i) i)

theorem adj_hasJet(A:ℝ→Matrix ι ι ℝ)(H:∀i j,HasJet (fun m↦A m i j))(i j:ι):
    HasJet (fun m↦(A m).adjugate i j):=by
  simp_rw [Matrix.adjugate_apply]
  apply det_hasJet
  intro a b
  by_cases K:a=j
  · subst a
    simp only [updateRow_self]
    exact ⟨0,jet_constant _⟩
  · simp only [updateRow_ne K]
    exact H a b

def gram{N:ℕ}(B:ι→Poly N)(s m:ℝ):Matrix ι ι ℝ:=
  fun i j↦localMoment (B i*B j) s m

def cross{N:ℕ}(B:ι→Poly N)(p:Poly N)(s m:ℝ)(i:ι):ℝ:=
  localMoment (B i*p) s m

def norm0{N:ℕ}(p:Poly N)(s m:ℝ):ℝ:=localMoment (p*p) s m

def numerator{N:ℕ}(B:ι→Poly N)(p:Poly N)(s m:ℝ):ℝ:=
  ∑ i,∑ j,cross B p s m i*(gram B s m).adjugate i j*cross B p s m j

def correction{N:ℕ}(B:ι→Poly N)(p:Poly N)(s m:ℝ):ℝ:=
  numerator B p s m/(gram B s m).det

def movingNorm{N:ℕ}(B:ι→Poly N)(p:Poly N)(s m:ℝ):ℝ:=
  norm0 p s m-correction B p s m

theorem gram_jet{N:ℕ}(B:ι→Poly N)(s:ℝ)(i j:ι):
    EJet (fun m↦gram B s m i j) (localCurvature (B i*B j) s):=local_jet _ _
theorem cross_jet{N:ℕ}(B:ι→Poly N)(p:Poly N)(s:ℝ)(i:ι):
    EJet (fun m↦cross B p s m i) (localCurvature (B i*p) s):=local_jet _ _

theorem numerator_jet{N:ℕ}(B:ι→Poly N)(p:Poly N)(s:ℝ)
    (O:∀i,cross B p s 0 i=0):EJet (numerator B p s) 0:=by
  have A(i j:ι):HasJet (fun m↦(gram B s m).adjugate i j):=
    adj_hasJet (gram B s) (fun a b↦⟨_,gram_jet B s a b⟩) i j
  have T(i j:ι):EJet (fun m↦cross B p s m i*(gram B s m).adjugate i j*cross B p s m j) 0:=by
    obtain ⟨a,H⟩:=A i j
    simpa only [O,mul_zero,zero_mul,add_zero] using
      jet_mul (jet_mul (cross_jet B p s i) H) (cross_jet B p s j)
  have U(i:ι):EJet (fun m↦∑j:ι,cross B p s m i*(gram B s m).adjugate i j*cross B p s m j) 0:=by
    simpa using jet_sum univ (fun j m↦cross B p s m i*(gram B s m).adjugate i j*cross B p s m j)
      (fun _↦0) (fun j _↦T i j)
  change EJet (fun m↦∑i:ι,∑j:ι,cross B p s m i*(gram B s m).adjugate i j*cross B p s m j) 0
  simpa using jet_sum univ (fun i m↦∑j:ι,cross B p s m i*(gram B s m).adjugate i j*cross B p s m j)
    (fun _↦0) (fun i _↦U i)

theorem correction_jet{N:ℕ}(B:ι→Poly N)(p:Poly N)(s:ℝ)
    (O:∀i,cross B p s 0 i=0)(D:(gram B s 0).det≠0):
    EJet (correction B p s) 0:=by
  obtain ⟨a,A⟩:=det_hasJet (gram B s) (fun i j↦⟨_,gram_jet B s i j⟩)
  have Q:numerator B p s 0=0:=by simp [numerator,O]
  change EJet (fun m↦numerator B p s m/(gram B s m).det) 0
  simpa only [Q,zero_div,zero_mul,sub_zero] using jet_div (numerator_jet B p s O) A D

theorem moving_norm_jet{N:ℕ}(B:ι→Poly N)(p:Poly N)(s:ℝ)
    (O:∀i,cross B p s 0 i=0)(D:(gram B s 0).det≠0):
    EJet (movingNorm B p s) (localCurvature (p*p) s):=by
  change EJet (fun m↦localMoment (p*p) s m-correction B p s m) _
  simpa only [sub_zero] using jet_sub (local_jet (p*p) s) (correction_jet B p s O D)

/-- Any nondegenerate measured lower-charge Gram remains nondegenerate
in a true neighborhood of the conformal point. -/
theorem gram_nonzero_near{N:ℕ}(B:ι→Poly N)(s:ℝ)(D:(gram B s 0).det≠0):
    ∀ᶠ m in 𝓝 (0:ℝ),(gram B s m).det≠0:=by
  obtain ⟨a,A⟩:=det_hasJet (gram B s) (fun i j↦⟨_,gram_jet B s i j⟩)
  exact A.first.continuousAt.eventually_ne D

#print axioms moving_norm_jet
#print axioms gram_nonzero_near
end AdS5CFT4.Localization.MassLocal

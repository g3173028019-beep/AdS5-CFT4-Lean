import AdS5CFT4.Protected.GlobalContactNullHarmonic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import AdS5CFT4.Protected.GlobalContactPhysicalWave
/-! The complete local normal-ordered quartic (all particle
number changes retained) has zero actual measured diagonal
on the genuine nonzero leading-twist even-spin state.
Other interactions and derivative vertices are not included. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalContactSpin
open Finset MvPolynomial Complex
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def fullNormal(f:ι→ℂ)(Q:P ι):P ι:=
 (create f)^4*Q+C 4*(create f)^3*annih f Q+
 C 6*(create f)^2*annih f (annih f Q)+
 C 4*create f*annih f (annih f (annih f Q))+
 annih f (annih f (annih f (annih f Q)))

theorem create_degree(f:ι→ℂ):(create f).IsHomogeneous 1:=by
 unfold create
 exact IsHomogeneous.sum _ _ _ (fun i _=>isHomogeneous_C_mul_X _ _)
theorem annih_degree(f:ι→ℂ)(Q:P ι)(h:Q.IsHomogeneous 2):(annih f Q).IsHomogeneous 1:=by
 unfold annih
 exact IsHomogeneous.sum _ _ _ (fun i _=>(h.pderiv (i:=i)).C_mul _)
lemma annih_zero(f:ι→ℂ):annih f (0:P ι)=0:=by simp [annih]

theorem primary_degree(d l:ℕ)(s:Fin (l+1)→ℂ):(primaryState d l s).IsHomogeneous 2:=by
 unfold primaryState
 exact IsHomogeneous.sum _ _ _ (fun k _=>(isHomogeneous_C_mul_X _ k).mul (isHomogeneous_X ℂ (mirror k)))

theorem full_normal_measured_zero(f:ι→ℂ)(Q:P ι)(hQ:Q.IsHomogeneous 2)
 (hz:annih f (annih f Q)=0):Gaussian.inner Q (fullNormal f Q)=0:=by
 have H4:(C 4*(create f)^3*annih f Q:P ι).IsHomogeneous 4:=by
   have T:=(((create_degree f).pow 3).C_mul (4:ℂ)).mul (annih_degree f Q hQ)
   simpa using T
 have H6:((create f)^4*Q).IsHomogeneous 6:=by
   have T:=((create_degree f).pow 4).mul hQ
   simpa using T
 have E:fullNormal f Q=(create f)^4*Q+C 4*(create f)^3*annih f Q:=by
   unfold fullNormal
   rw [hz,annih_zero]
   simp [annih_zero]
 rw [E,Gaussian.inner_coeff]
 apply sum_eq_zero;intro d hd
 have D:d.degree=2:=by by_contra! H;exact (mem_support_iff.mp hd) (hQ.coeff_eq_zero H)
 rw [MvPolynomial.coeff_add,H4.coeff_eq_zero (by rw [D];omega),H6.coeff_eq_zero (by rw [D];omega)]
 simp

/-- The arbitrary canonical KG normalizations of the genuine
one-particle descendant modes cancel in the physical packet.
The prior actual GFF/KG Hilbert identification supplies
these nonzero canonical factors. -/
def physicalPacket(d l:ℕ)(scale:Fin (l+1)→ℂ)(t r:ℝ)(s:Fin 4→ℝ)(k:Fin (l+1)):ℂ:=
 wave d k nullV (point t r s)/scale k

theorem actual_physical_contact(d l:ℕ)(hd:0<d)(hl:0<l)(he:Even l)
 (scale:Fin (l+1)→ℂ)(hs:∀i,scale i≠0)(t r:ℝ)(s:Fin 4→ℝ)(hr:0<Real.cos r):
 0<(Gaussian.inner (primaryState d l scale) (primaryState d l scale)).re ∧
 Gaussian.inner (primaryState d l scale) (fullNormal (physicalPacket d l scale t r s) (primaryState d l scale))=0:=by
 constructor
 · exact Gaussian.self_pos _ (nonzero_even_primary d l hd hl he scale hs)
 · apply full_normal_measured_zero _ _ (primary_degree d l scale)
   apply actual_primary_annih d l hd hl nullV (point t r s) (point_nonzero t r s hr)
   intro i
   unfold physicalPacket
   field_simp [hs i]

#print axioms full_normal_measured_zero
#print axioms actual_physical_contact
end AdS5CFT4.Protected.GlobalContactSpin

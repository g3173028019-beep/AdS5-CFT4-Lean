import AdS5CFT4.SUSY.RankNormalMode
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
/-! Lorentzian local UV KG norm and radial symplectic form for the
actual magnetic D5 spectator. Induced open AdS4 metric has volume
factor z^-4 and inverse time/radial coefficient z² up to a common
radius. Use its true scalar kinetic action: the time-slice KG weight
is z^-2 (not the spacetime L² density). This does not concern the
separate nonzero Euclidean momentum generating function. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankNormal
open Real MeasureTheory Set
def UVWeight(Δ z:ℝ):ℝ:=z^(-2:ℝ)*(z^Δ)^2
lemma actual_UV_weight(Δ:ℝ){z:ℝ}(H:0<z):
 UVWeight Δ z=z^(2*Δ-2):=by
 unfold UVWeight
 rw [←rpow_natCast,←rpow_mul H.le,←rpow_add H]
 congr 1
 ring
theorem UV_normalizable(Δ:ℝ):
 IntegrableOn (UVWeight Δ) (Ioo (0:ℝ) 1) ↔ 1/2<Δ:=by
 have E:EqOn (UVWeight Δ) (fun z:ℝ=>z^(2*Δ-2)) (Ioo 0 1):=
   fun z hz=>actual_UV_weight Δ hz.1
 rw [integrableOn_congr_fun E measurableSet_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
 constructor <;>intro h <;>linarith
theorem actual_lower_root(l:ℕ):
 ((1-(l:ℝ))*((1-(l:ℝ))-3))=massSq l:=by unfold massSq;ring
theorem lower_branch_UV(l:ℕ):
 IntegrableOn (UVWeight (1-(l:ℝ))) (Ioo (0:ℝ) 1) ↔ l=0:=by
 rw [UV_normalizable]
 constructor
 · intro H
   by_contra e
   have A:1≤l:=Nat.one_le_iff_ne_zero.mpr e
   have B:(1:ℝ)≤l:=by exact_mod_cast A
   linarith
 · rintro rfl;norm_num
theorem upper_branch_UV(l:ℕ):
 IntegrableOn (UVWeight ((l:ℝ)+2)) (Ioo (0:ℝ) 1):=
 (UV_normalizable _).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) l])
def zeroRadial(a b z:ℝ):ℝ:=a*z+b*z^2
lemma zero_jet(a b z:ℝ):HasDerivAt (zeroRadial a b) (a+2*b*z) z:=by
 unfold zeroRadial
 apply (((hasDerivAt_id' z).const_mul a).add ((hasDerivAt_pow 2 z).const_mul b)).congr_deriv
 simp
 ring
def radialFlux(a b a' b' z:ℝ):ℝ:=
 (zeroRadial a b z*deriv (zeroRadial a' b') z-
  zeroRadial a' b' z*deriv (zeroRadial a b) z)/z^2
theorem actual_symplectic_flux(a b a' b':ℝ){z:ℝ}(H:0<z):
 radialFlux a b a' b' z=a*b'-a'*b:=by
 rw [radialFlux,(zero_jet a b z).deriv,(zero_jet a' b' z).deriv]
 unfold zeroRadial
 field_simp [H.ne'] <;>ring
theorem Robin_zero_flux(f a a':ℝ){z:ℝ}(H:0<z):
 radialFlux a (f*a) a' (f*a') z=0:=by
 rw [actual_symplectic_flux a (f*a) a' (f*a') H]
 ring
theorem maximal_Robin(f a b:ℝ){z:ℝ}(H:0<z):
 (∀u:ℝ,radialFlux a b u (f*u) z=0)↔b=f*a:=by
 constructor
 · intro E
   have Q:=E 1
   rw [actual_symplectic_flux _ _ _ _ H] at Q
   linarith
 · intro E
   rw [E]
   exact fun u=>Robin_zero_flux f a u H
#print axioms UV_normalizable
#print axioms lower_branch_UV
#print axioms actual_symplectic_flux
#print axioms maximal_Robin
end AdS5CFT4.SUSY.RankNormal

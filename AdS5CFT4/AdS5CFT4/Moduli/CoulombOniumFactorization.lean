import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Actual radial s-wave quadratic-form ground-state factorization
for the leading nonrelativistic Coulomb potential. The half-line
boundary conditions and integrability are explicit. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombOnium
open Real Set MeasureTheory Filter
open scoped Topology
def energy0(μ κ:ℝ):ℝ:= -μ*κ^2/2
def drift(a r:ℝ):ℝ:=1/r-a
def radialDensity(μ κ:ℝ)(u v:ℝ→ℝ)(r:ℝ):ℝ:=
 (v r)^2/(2*μ)-κ*(u r)^2/r
def normDensity(u:ℝ→ℝ)(r:ℝ):ℝ:=(u r)^2
def excess(μ κ:ℝ)(u v:ℝ→ℝ)(r:ℝ):ℝ:=
 (v r-drift (μ*κ) r*u r)^2/(2*μ)
def surface(μ κ:ℝ)(u:ℝ→ℝ)(r:ℝ):ℝ:=
 drift (μ*κ) r*(u r)^2/(2*μ)
lemma drift_jet(a:ℝ){r:ℝ}(rn:r≠0):HasDerivAt (drift a) (-1/r^2) r:=by
 unfold drift
 have H:=((hasDerivAt_const r (1:ℝ)).div (hasDerivAt_id r) rn).sub_const a
 simpa [Pi.div_apply] using H
theorem actual_factorization_surface{μ κ:ℝ}(mp:0<μ)(u v:ℝ→ℝ){r:ℝ}(rp:0<r)
 (D:HasDerivAt u (v r) r):
 HasDerivAt (surface μ κ u)
  (radialDensity μ κ u v r-energy0 μ κ*normDensity u r-excess μ κ u v r) r:=by
 unfold surface
 have H:=((drift_jet (μ*κ) rp.ne').mul (D.pow 2)).div_const (2*μ)
 apply H.congr_deriv
 unfold radialDensity normDensity energy0 excess drift
 simp only [Pi.pow_apply]
 field_simp [mp.ne',rp.ne']
 <;>ring
def radialForm(μ κ:ℝ)(u v:ℝ→ℝ):ℝ:=∫r in Ioi (0:ℝ),radialDensity μ κ u v r
def radialNorm(u:ℝ→ℝ):ℝ:=∫r in Ioi (0:ℝ),normDensity u r
structure Admissible(μ κ:ℝ)(u v:ℝ→ℝ):Prop where
 jet:∀r>0,HasDerivAt u (v r) r
 intForm:IntegrableOn (radialDensity μ κ u v) (Ioi 0)
 intNorm:IntegrableOn (normDensity u) (Ioi 0)
 intExcess:IntegrableOn (excess μ κ u v) (Ioi 0)
 boundaryCont:ContinuousWithinAt (surface μ κ u) (Ici 0) 0
 boundaryZero:surface μ κ u 0=0
 boundaryTop:Tendsto (surface μ κ u) atTop (𝓝 0)
theorem true_radial_factorization{μ κ:ℝ}(mp:0<μ)(u v:ℝ→ℝ)(A:Admissible μ κ u v):
 radialForm μ κ u v-energy0 μ κ*radialNorm u=∫r in Ioi (0:ℝ),excess μ κ u v r:=by
 have I:IntegrableOn (fun r=>radialDensity μ κ u v r-energy0 μ κ*normDensity u r-excess μ κ u v r) (Ioi 0):=
  (A.intForm.sub (A.intNorm.const_mul _)).sub A.intExcess
 have D(r:ℝ)(hr:r∈Ioi (0:ℝ)):=actual_factorization_surface (κ:=κ) mp u v hr (A.jet r hr)
 have E:=integral_Ioi_of_hasDerivAt_of_tendsto A.boundaryCont D I A.boundaryTop
 rw [A.boundaryZero,sub_zero] at E
 have J:(∫r in Ioi (0:ℝ),radialDensity μ κ u v r-energy0 μ κ*normDensity u r-excess μ κ u v r)=
     (∫r in Ioi (0:ℝ),radialDensity μ κ u v r-energy0 μ κ*normDensity u r)-(∫r in Ioi (0:ℝ),excess μ κ u v r):=
  integral_sub (A.intForm.sub (A.intNorm.const_mul (energy0 μ κ))) A.intExcess
 have K:(∫r in Ioi (0:ℝ),radialDensity μ κ u v r-energy0 μ κ*normDensity u r)=
     (∫r in Ioi (0:ℝ),radialDensity μ κ u v r)-(∫r in Ioi (0:ℝ),energy0 μ κ*normDensity u r):=
  integral_sub A.intForm (A.intNorm.const_mul (energy0 μ κ))
 rw [J,K,integral_const_mul] at E
 unfold radialForm radialNorm
 linarith only [E]
theorem actual_radial_lower_bound{μ κ:ℝ}(mp:0<μ)(u v:ℝ→ℝ)(A:Admissible μ κ u v):
 energy0 μ κ*radialNorm u≤radialForm μ κ u v:=by
 have H:=true_radial_factorization mp u v A
 have P:0≤∫r in Ioi (0:ℝ),excess μ κ u v r:=by
  apply integral_nonneg
  intro r
  unfold excess
  positivity
 linarith only [H,P]
#print axioms actual_factorization_surface
#print axioms true_radial_factorization
#print axioms actual_radial_lower_bound
end AdS5CFT4.Moduli.CoulombOnium

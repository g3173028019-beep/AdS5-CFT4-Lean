import AdS5CFT4.Gauge.GlobalMaxwellNormalizable
import AdS5CFT4.Protected.GlobalCylinderEndpoint
import AdS5CFT4.Protected.KKVectorSourceUnit
/-! Selected transverse current positive-frequency spectral weight
on the global cylinder. True bulk vector wave ψ=x^((ℓ+1)/2)(1−x)P_n,
physical time kinetic weight b=L/[2(1−x)] and outgoing radial
flux 2Lxψ′/g₅². The generic measured Jacobi norm and boundary
endpoint are reused (Δ=3 in polynomial notation, no scalar
physical source substitution). Conditional canonical pole weight
from these normalizable modes, not a global retarded BVP proof. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalMaxwell
open Real Filter Set Polynomial MeasureTheory
open scoped Topology Polynomial ComplexConjugate
open AdS5CFT4.Moduli.GlobalKG (closedNorm jacobiNorm norm_formula crossWeight radialWeight
  measuredKGnorm positive_measured_KGnorm temporal actual_positive_KG_current omega)
open AdS4CFT3.GlobalSpectrum (prefactor logPrefactor)
namespace Residue

def slopeUV(l n:ℕ)(x:ℝ):ℝ:=x^(((l+1:ℕ):ℝ)/2)*
    ((1-x)*(P false l n).derivative.eval x+
      ((1-x)*((l+1:ℕ):ℝ)/(2*x)-1)*(P false l n).eval x)
theorem true_derivative {x:ℝ}(xp:0<x)(xh:x<1)(l n:ℕ):
    deriv (mode false l n) x=slopeUV l n x:=by
  rw [(actual_mode_first false l n xp xh).deriv]
  unfold slopeUV modeD I A
  simp only [prefactor,logPrefactor,indicialL,indicialD,Bool.false_eq_true,ite_false]
  norm_num
  field_simp [xp.ne',(sub_pos.mpr xh).ne'] <;>ring
theorem true_boundary_derivative(l n:ℕ):
    Tendsto (deriv (mode false l n)) (𝓝[<] (1:ℝ)) (𝓝 (-(P false l n).eval 1)):=by
  have C:ContinuousAt (slopeUV l n) 1:=by
    unfold slopeUV
    apply (continuousAt_id.rpow_const (Or.inl one_ne_zero)).mul
    apply ((continuousAt_const.sub continuousAt_id).mul (P false l n).derivative.differentiable.continuous.continuousAt).add
    apply ContinuousAt.mul _ (P false l n).differentiable.continuous.continuousAt
    exact (((continuousAt_const.sub continuousAt_id).mul continuousAt_const).div
      (continuousAt_const.mul continuousAt_id) (show (2:ℝ)*1≠0 by norm_num)).sub continuousAt_const
  have E:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  simp [slopeUV] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with x xh xp
  exact (true_derivative xp xh l n).symm

def radialFlux(L g2:ℝ)(l n:ℕ)(x:ℝ):ℝ:=magneticRadial L x/g2*deriv (mode false l n) x
def boundaryAmp(L g2:ℝ)(l n:ℕ):ℝ:= -(2*L/g2)*(P false l n).eval 1
theorem true_boundary_flux(L g2:ℝ)(l n:ℕ):
    Tendsto (radialFlux L g2 l n) (𝓝[<] (1:ℝ)) (𝓝 (boundaryAmp L g2 l n)):=by
  have C:ContinuousAt (fun x:ℝ=>magneticRadial L x/g2) 1:=by unfold magneticRadial;fun_prop
  have E:=(C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))).mul (true_boundary_derivative l n)
  change Tendsto (fun x:ℝ=>2*L*x/g2*deriv (mode false l n) x) _ _
  simpa [boundaryAmp,magneticRadial,mul_neg,neg_mul] using E

/-- Actual Maxwell symplectic current for a unit angular harmonic.
b is independently measured from both raised inverse factors in
GlobalMaxwellMetric.actual_weights. The positive temporal factor
2ω is from the true oscillating phase. -/
def canonicalModeCurrent(L g2:ℝ)(l n:ℕ)(x t:ℝ):ℂ:=
    ((vectorNormDensity L l n x/g2:ℝ):ℂ)*
      (Complex.I*(star (temporal (frequency false l n) t)*deriv (temporal (frequency false l n)) t-
        star (deriv (temporal (frequency false l n)) t)*temporal (frequency false l n) t))
theorem actual_mode_current(L g2:ℝ)(l n:ℕ)(x t:ℝ):
    canonicalModeCurrent L g2 l n x t=
      ((2*frequency false l n/g2*vectorNormDensity L l n x:ℝ):ℂ):=by
  rw [canonicalModeCurrent,actual_positive_KG_current]
  push_cast;ring

theorem actual_vector_norm(L:ℝ)(l n:ℕ):
    (∫x in (0:ℝ)..1,vectorNormDensity L l n x)=L/2*closedNorm 3 l n:=by
  rw [←norm_formula (Δ:=3) (by norm_num)]
  unfold jacobiNorm
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  rw [vector_norm_exact hx.1 hx.2]
  unfold crossWeight radialWeight
  simp only [P,effectiveD,Bool.false_eq_true,ite_false,show (3:ℝ)-2=1 by norm_num,rpow_one]
  rw [←Real.rpow_natCast]
  push_cast;ring

def modeNorm(L g2:ℝ)(l n:ℕ):ℝ:=
    2*frequency false l n/g2*(∫x in (0:ℝ)..1,vectorNormDensity L l n x)
def poleWeight(L g2:ℝ)(l n:ℕ):ℝ:=(boundaryAmp L g2 l n)^2/modeNorm L g2 l n
theorem actual_maxwell_mode_norm {L g2:ℝ}(lp:0<L)(gp:0<g2)(l n:ℕ):
    modeNorm L g2 l n=measuredKGnorm L 3 l n/(g2*L^2):=by
  rw [modeNorm,actual_vector_norm,(positive_measured_KGnorm lp (Δ:=3) (by norm_num) l n).1]
  change 2*omega 3 l n/g2*(L/2*closedNorm 3 l n)=_
  field_simp [lp.ne',gp.ne'] <;>ring

open AdS5CFT4.Protected.GlobalCylinder (radialResidue physical_radialResidue)
theorem true_pole_weight {L g2:ℝ}(lp:0<L)(gp:0<g2)(l n:ℕ):
    poleWeight L g2 l n=4*L/g2*((n:ℝ)+1)*(n+l+2):=by
  have H:=physical_radialResidue lp (Δ:=3) (by norm_num) l n
  have hp:= (positive_measured_KGnorm lp (Δ:=3) (by norm_num) l n).2
  have B:radialResidue L 3 l n=((n:ℝ)+1)*(n+l+2)/L^3:=by
    rw [H,show (n:ℝ)+3-1=n+2 by ring,show (3:ℝ)-1=2 by norm_num,
      show (n:ℝ)+2=(n+1)+1 by ring,Gamma_add_one (by positivity:(n:ℝ)+1≠0),
      show (n:ℝ)+l+3=(n+l+2)+1 by ring,Gamma_add_one (by positivity:(n:ℝ)+l+2≠0)]
    rw [Gamma_nat_eq_factorial]
    norm_num
    field_simp [lp.ne',show (n.factorial:ℝ)≠0 by positivity,
      (Gamma_pos_of_pos (by positivity):(0:ℝ)<Gamma ((n:ℝ)+l+2)).ne'] <;>ring
  calc
    _=4*L^4/g2*radialResidue L 3 l n:=by
      rw [poleWeight,actual_maxwell_mode_norm lp gp]
      unfold radialResidue boundaryAmp
      change (-(2*L/g2)*(AdS5CFT4.Moduli.GlobalKG.poly 3 l n).eval 1)^2/
        (measuredKGnorm L 3 l n/(g2*L^2))=_
      field_simp [lp.ne',gp.ne',hp.ne'] <;>ring
    _=_:=by rw [B];field_simp [lp.ne',gp.ne'] <;>ring
open AdS5CFT4.Protected.KK.RVector (inverseCoupling physical_source)
theorem true_D3_weight {gs α L G10 G r:ℝ}(hg:0<gs)(ha:0<α)(lp:0<L)(ht:0<G10)
    (hG:0<G)(hr:0<r)(N:ℕ)(hn:0<N)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G)(l n:ℕ):
    poleWeight L (L/inverseCoupling L G) l n=(N:ℝ)^2/(2*π^2)*((n:ℝ)+1)*(n+l+2):=by
  have h:inverseCoupling L G=(N:ℝ)^2/(8*π^2):=(physical_source hg ha lp ht hG hr N flux iib red).1
  have gp : 0 < inverseCoupling L G:=by rw [h];positivity
  rw [true_pole_weight lp (div_pos lp gp),h]
  field_simp [lp.ne',pi_ne_zero,show (N:ℝ)≠0 by exact_mod_cast hn.ne'] <;>ring

#print axioms true_boundary_flux
#print axioms actual_mode_current
#print axioms true_pole_weight
#print axioms true_D3_weight
end Residue
end AdS5CFT4.Gauge.GlobalMaxwell

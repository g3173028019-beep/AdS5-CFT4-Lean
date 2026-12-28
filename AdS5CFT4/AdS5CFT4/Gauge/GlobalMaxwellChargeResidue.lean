import AdS5CFT4.Gauge.GlobalMaxwellResidue
/-! Longitudinal physical charge spectral weight. The longitudinal
coordinate is an electric flux Q, not a scalar gauge-field source.
For e^{-iωτ}, A_x=i E_x e^{-iωτ} and π_x=Q e^{-iωτ}/g₅².
Their canonical symplectic product must carry 1/λ from the genuine
radial constraint; substituting the transverse norm is incorrect. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalMaxwell
open Real Filter Set Polynomial MeasureTheory
open scoped Topology Polynomial ComplexConjugate
open AdS5CFT4.Moduli.GlobalKG (closedNorm jacobiNorm norm_formula crossWeight radialWeight
  measuredKGnorm positive_measured_KGnorm temporal omega)
open AdS5CFT4.Protected.GlobalCylinder (radialResidue physical_radialResidue)
open AdS5CFT4.Protected.KK.RVector (inverseCoupling physical_source)
namespace ChargeResidue

def A_x(L:ℝ)(l n:ℕ)(x t:ℝ):ℂ:=Complex.I*(Ex L (frequency true l n)
    (angularEigen true l) (mode true l n) x:ℂ)*temporal (frequency true l n) t
def momentum(g2:ℝ)(l n:ℕ)(x t:ℝ):ℂ:=(mode true l n x/g2:ℝ)*temporal (frequency true l n) t

theorem actual_spatial_potential(L:ℝ)(l n:ℕ)(x t:ℝ):
    (A_x L l n x t).re=potentialX L (frequency true l n) (angularEigen true l)
      (mode true l n) t x 1:=by
  simp only [A_x,temporal,potentialX,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring
theorem actual_momentum {L g2 x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1)
    (l n:ℕ)(hl:1≤l)(t:ℝ):
    (momentum g2 l n x t).re=electricRadial L x/g2*
      rawElectric L (frequency true l n) (angularEigen true l) (mode true l n) t x 1:=by
  rw [(actual_longitudinal_potential_tower lp xp xh l n hl t 1).1]
  have E:0<electricRadial L x:=(positive_weights lp xp xh).1
  simp only [momentum,temporal,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  field_simp [E.ne'] <;>ring

def canonicalCurrent(L g2:ℝ)(l n:ℕ)(x t:ℝ):ℂ:=
    Complex.I*(star (A_x L l n x t)*momentum g2 l n x t-
      star (momentum g2 l n x t)*A_x L l n x t)

lemma standard_symplectic (e q c s:ℝ)(H:c^2+s^2=1):
    Complex.I*(star (Complex.I*(e:ℂ)*((c:ℂ)-Complex.I*s))*
      ((q:ℂ)*((c:ℂ)-Complex.I*s))-
      star ((q:ℂ)*((c:ℂ)-Complex.I*s))*
        (Complex.I*(e:ℂ)*((c:ℂ)-Complex.I*s)))=(2*e*q:ℝ):=by
  apply Complex.ext
  · simp only [Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    linear_combination (2*e*q)*H
  · simp only [Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring

theorem actual_canonical_current {L g2 x:ℝ}(lp:0<L)(gp:0<g2)(xp:0<x)(l n:ℕ)(hl:1≤l)(t:ℝ):
    canonicalCurrent L g2 l n x t=
       ((2*frequency true l n/(angularEigen true l*g2)*scalarNormDensity L l n x:ℝ):ℂ):=by
  have hp:0<angularEigen true l:=by
    simp [angularEigen]
    have P:0<(l:ℝ):=by exact_mod_cast (show 0<l by omega)
    positivity
  have m:0<magneticRadial L x:=by unfold magneticRadial;positivity
  unfold canonicalCurrent A_x momentum temporal
  rw [standard_symplectic _ _ _ _ (by nlinarith [Real.sin_sq_add_cos_sq (frequency true l n*t)])]
  apply congrArg Complex.ofReal
  unfold scalarNormDensity Ex
  field_simp [gp.ne',hp.ne',m.ne'] <;>ring

theorem actual_charge_norm {L:ℝ}(lp:0<L)(l n:ℕ):
    (∫x in (0:ℝ)..1,scalarNormDensity L l n x)=1/(2*L)*closedNorm 2 l n:=by
  rw [←norm_formula (Δ:=2) (by norm_num)]
  unfold jacobiNorm
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  rw [scalar_norm_exact lp hx.1]
  unfold crossWeight radialWeight
  simp only [P,effectiveD,ite_true,sub_self,rpow_zero,mul_one]
  rw [←Real.rpow_natCast]
  push_cast;ring

def modeNorm(L g2:ℝ)(l n:ℕ):ℝ:=
    2*frequency true l n/(angularEigen true l*g2)*(∫x in (0:ℝ)..1,scalarNormDensity L l n x)
def boundaryAmp(g2:ℝ)(l n:ℕ):ℝ:=(P true l n).eval 1/g2
def poleWeight(L g2:ℝ)(l n:ℕ):ℝ:=(boundaryAmp g2 l n)^2/modeNorm L g2 l n

theorem true_boundary_charge(g2:ℝ)(l n:ℕ):
    Tendsto (fun x=>mode true l n x/g2) (𝓝[<] (1:ℝ)) (𝓝 (boundaryAmp g2 l n)):=
  (actual_UV_charge l n).div_const g2

theorem actual_longitudinal_mode_norm {L g2:ℝ}(lp:0<L)(gp:0<g2)(l n:ℕ)(hl:1≤l):
    modeNorm L g2 l n=measuredKGnorm L 2 l n/(angularEigen true l*g2*L^4):=by
  have hp:0<angularEigen true l:=by
    simp [angularEigen]
    have P:0<(l:ℝ):=by exact_mod_cast (show 0<l by omega)
    positivity
  rw [modeNorm,actual_charge_norm lp,(positive_measured_KGnorm lp (Δ:=2) (by norm_num) l n).1]
  change 2*omega 2 l n/(angularEigen true l*g2)*(1/(2*L)*closedNorm 2 l n)=_
  field_simp [lp.ne',gp.ne',hp.ne'] <;>ring

theorem true_charge_weight {L g2:ℝ}(lp:0<L)(gp:0<g2)(l n:ℕ)(hl:1≤l):
    poleWeight L g2 l n=L/g2*angularEigen true l:=by
  have H:=physical_radialResidue lp (Δ:=2) (by norm_num) l n
  have hg:0<Gamma ((n:ℝ)+l+2):=Gamma_pos_of_pos (by positivity)
  have hp:0<angularEigen true l:=by
    simp [angularEigen]
    have P:0<(l:ℝ):=by exact_mod_cast (show 0<l by omega)
    positivity
  have pos:0<measuredKGnorm L 2 l n:=(positive_measured_KGnorm lp (Δ:=2) (by norm_num) l n).2
  have Z:radialResidue L 2 l n=1/L^3:=by
    rw [H,show (n:ℝ)+2-1=n+1 by ring,Gamma_nat_eq_factorial]
    norm_num
    field_simp [lp.ne',hg.ne',show (n.factorial:ℝ)≠0 by positivity]
  calc
    _=angularEigen true l*L^4/g2*radialResidue L 2 l n:=by
      rw [poleWeight,actual_longitudinal_mode_norm lp gp l n hl]
      unfold boundaryAmp radialResidue
      change ((AdS5CFT4.Moduli.GlobalKG.poly 2 l n).eval 1/g2)^2/
          (measuredKGnorm L 2 l n/(angularEigen true l*g2*L^4))=_
      field_simp [lp.ne',gp.ne',hp.ne',pos.ne'] <;>ring
    _=_:=by rw [Z];field_simp [lp.ne',gp.ne'] <;>ring

theorem true_D3_charge_weight {gs α L G10 G r:ℝ}(hg:0<gs)(ha:0<α)(lp:0<L)(ht:0<G10)
    (hG:0<G)(hr:0<r)(N:ℕ)(hn:0<N)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G)(l n:ℕ)
    (hl:1≤l):
    poleWeight L (L/inverseCoupling L G) l n=(N:ℝ)^2/(8*π^2)*((l:ℝ)*(l+2)):=by
  have h:inverseCoupling L G=(N:ℝ)^2/(8*π^2):=(physical_source hg ha lp ht hG hr N flux iib red).1
  have gp : 0 < inverseCoupling L G:=by rw [h];positivity
  rw [true_charge_weight lp (div_pos lp gp) l n hl,h]
  simp [angularEigen]
  field_simp [lp.ne',pi_ne_zero,show (N:ℝ)≠0 by exact_mod_cast hn.ne'] <;> simp <;> ring

#print axioms actual_momentum
#print axioms actual_canonical_current
#print axioms true_boundary_charge
#print axioms true_charge_weight
#print axioms true_D3_charge_weight
end ChargeResidue
end AdS5CFT4.Gauge.GlobalMaxwell

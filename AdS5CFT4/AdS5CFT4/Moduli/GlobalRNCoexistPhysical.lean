import AdS5CFT4.Moduli.GlobalRNCoexistParam
/-! Real physical small/large spherical RN saddles at each nonzero
subcritical fixed charge. Their matched temperature/intrinsically
computed energy and area thermodynamic free energy, nonextremality,
outer horizon and positive fixed-charge heat capacities are checked.
No claim that other IIB sectors or geometries cannot dominate. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN
open Real Set Filter
open scoped Topology

theorem scaled_horizon_bracket {L H:ℝ}(Lp:0<L)(Hp:0<H)(a:ℝ):
    horizonBracket L H a=scaledBracket (scaledCharge L a) (scaledRadius L H):=by
  unfold horizonBracket scaledBracket scaledCharge scaledRadius
  field_simp [Lp.ne',Hp.ne'] <;>ring

theorem normalized_canonical_free {L G H:ℝ}(Lp:0<L)(Gp:0<G)(Hp:0<H)(a:ℝ):
    canonicalFree L G H a=Real.pi*L^2/(8*G)*scaledFree (scaledCharge L a) (scaledRadius L H):=by
  rw [canonical_free_actual Lp Gp Hp]
  unfold scaledFree scaledCharge scaledRadius
  field_simp [Lp.ne',Hp.ne',Gp.ne'] <;>ring

def coexLarge(L x:ℝ):ℝ:=L*sqrt (coexY x)
def coexSmall(L x:ℝ):ℝ:=x*coexLarge L x

theorem coex_radius_pos {L x:ℝ}(Lp:0<L)(xp:0<x)(x1:x<1):
    0<coexSmall L x ∧ coexSmall L x<coexLarge L x:=by
  have B:0<coexLarge L x:=mul_pos Lp (sqrt_pos.mpr (coexY_pos xp.le))
  unfold coexSmall
  exact ⟨mul_pos xp B,by simpa using mul_lt_mul_of_pos_right x1 B⟩

theorem actual_scaled_radii {L x:ℝ}(Lp:0<L)(xp:0<x):
    scaledRadius L (coexSmall L x)=x^2*coexY x ∧
      scaledRadius L (coexLarge L x)=coexY x:=by
  have Y:=coexY_pos xp.le
  have B:scaledRadius L (coexLarge L x)=coexY x:=by
    unfold scaledRadius coexLarge
    rw [mul_pow,sq_sqrt Y.le]
    field_simp [Lp.ne']
  constructor
  · unfold scaledRadius coexSmall
    rw [mul_pow,mul_div_assoc]
    exact congrArg (fun z=>x^2*z) B
  · exact B

theorem actual_coexisting_saddles {L G x a:ℝ}(Lp:0<L)(Gp:0<G)(xp:0<x)(x1:x<1)
    (C:coexC x=scaledCharge L a):
    let s:=coexSmall L x
    let l:=coexLarge L x
    0<s ∧ s<l ∧ 0<temperature L s a ∧ 0<temperature L l a ∧
    temperature L s a=temperature L l a ∧ canonicalFree L G s a=canonicalFree L G l a ∧
    0<heatCapacity L G s a ∧ 0<heatCapacity L G l a ∧
    Global.areaEntropy G s<Global.areaEntropy G l ∧
    (∀r>s,0<lapse L (mass L s a) a r) ∧
    (∀r>l,0<lapse L (mass L l a) a r):=by
  dsimp only
  let s:=coexSmall L x
  let l:=coexLarge L x
  have R:=coex_radius_pos Lp xp x1
  have sp:0<s:=R.1
  have sl:s<l:=R.2
  have lp:0<l:=sp.trans sl
  have Y:=actual_scaled_radii Lp xp
  have hs:horizonBracket L s a=3*x*(1+x)^3/coexD x:=by
    rw [scaled_horizon_bracket Lp sp,←C]
    change scaledBracket (coexC x) (scaledRadius L (coexSmall L x))=_
    rw [Y.1,(coex_brackets xp).1]
  have hl:horizonBracket L l a=3*(1+x)^3/coexD x:=by
    rw [scaled_horizon_bracket Lp lp,←C]
    change scaledBracket (coexC x) (scaledRadius L (coexLarge L x))=_
    rw [Y.2,(coex_brackets xp).2]
  have D:=coexD_pos xp.le
  have HpS:0<horizonBracket L s a:=by rw [hs];positivity
  have HpL:0<horizonBracket L l a:=by rw [hl];positivity
  have tS:0<temperature L s a:=div_pos HpS (by positivity)
  have tL:0<temperature L l a:=div_pos HpL (by positivity)
  have Teq:temperature L s a=temperature L l a:=by
    unfold temperature
    rw [hs,hl]
    change (3*x*(1+x)^3/coexD x)/(2*Real.pi*(x*l))=_
    field_simp [xp.ne',lp.ne',D.ne',pi_ne_zero] <;>ring
  have Feq:canonicalFree L G s a=canonicalFree L G l a:=by
    rw [normalized_canonical_free Lp Gp sp,normalized_canonical_free Lp Gp lp,←C]
    change Real.pi*L^2/(8*G)*scaledFree (coexC x) (scaledRadius L (coexSmall L x))=
      Real.pi*L^2/(8*G)*scaledFree (coexC x) (scaledRadius L (coexLarge L x))
    rw [Y.1,Y.2,coex_free_equal xp]
  have Hs:0<thermalSlope L s a:=by
    rw [physical_slope_polynomial Lp sp,←C]
    change 0<L^4/(2*Real.pi*s^6)*slopePoly (coexC x) (scaledRadius L (coexSmall L x))
    rw [Y.1];exact mul_pos (by positivity) (coex_positive_slope xp x1).1
  have Hl:0<thermalSlope L l a:=by
    rw [physical_slope_polynomial Lp lp,←C]
    change 0<L^4/(2*Real.pi*l^6)*slopePoly (coexC x) (scaledRadius L (coexLarge L x))
    rw [Y.2];exact mul_pos (by positivity) (coex_positive_slope xp x1).2
  have entropyGap:Global.areaEntropy G s<Global.areaEntropy G l:=by
    rw [actual_entropy sp,actual_entropy lp]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ sl sp.le (by norm_num:3≠0)) (by positivity)) (by positivity)
  exact ⟨sp,sl,tS,tL,Teq,Feq,(heat_capacity_signs Gp sp tS).1.mpr Hs,
    (heat_capacity_signs Gp lp tL).1.mpr Hl,entropyGap,
    fun r hr=>exterior_positive Lp sp hr HpS.le,fun r hr=>exterior_positive Lp lp hr HpL.le⟩

theorem every_nonzero_subcritical_charge {L G a:ℝ}(Lp:0<L)(Gp:0<G)
    (cp:0<scaledCharge L a)(c1:scaledCharge L a<1/135):
    ∃s l:ℝ,0<s ∧ s<l ∧ 0<temperature L s a ∧ 0<temperature L l a ∧
      temperature L s a=temperature L l a ∧ canonicalFree L G s a=canonicalFree L G l a ∧
      0<heatCapacity L G s a ∧ 0<heatCapacity L G l a ∧
      Global.areaEntropy G s<Global.areaEntropy G l ∧
      (∀r>s,0<lapse L (mass L s a) a r) ∧ (∀r>l,0<lapse L (mass L l a) a r):=by
  obtain ⟨x,xp,x1,C⟩:=all_subcritical_param cp c1
  exact ⟨coexSmall L x,coexLarge L x,actual_coexisting_saddles Lp Gp xp x1 C⟩
#print axioms actual_coexisting_saddles
#print axioms every_nonzero_subcritical_charge
end AdS5CFT4.Moduli.Global.RN

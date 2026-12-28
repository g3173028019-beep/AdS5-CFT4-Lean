import AdS5CFT4.Perturbative.KonishiSOvResonantAngular
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! The actual mirror-charge tower of the first-resonance
homogeneous growing terms. Ordinary integrals/sums are proved on
ε<0. The zeta residue is then read from the genuine convergent
side; no ordinary integral is asserted at or beyond the pole. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open Real Complex MeasureTheory Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def mirrorHalf(a:ℕ):ℝ:=((a:ℝ)+1)/2
def radialTower(ε:ℝ):ℝ:=∑'a:ℕ,radialMass ε (mirrorHalf a)
def angularTower(ε:ℝ):ℂ:=∑'a:ℕ,∫u:ℝ,angularAtom ε (mirrorHalf a) u

theorem mirrorHalf_pos(a:ℕ):0< mirrorHalf a:=by unfold mirrorHalf;positivity

theorem radial_tower_term(ε:ℝ)(a:ℕ):
    radialMass ε (mirrorHalf a)=(2:ℝ)^(1-2*ε)*radialMass ε 1*(1/((a:ℝ)+1)^(1-2*ε)):=by
  rw [radial_mass_scale (mirrorHalf_pos a)]
  unfold mirrorHalf
  have A:0<(a:ℝ)+1:=by positivity
  rw [show 2*ε-1= -(1-2*ε) by ring,Real.div_rpow A.le (by norm_num:(0:ℝ)≤2)]
  rw [Real.rpow_neg A.le,Real.rpow_neg (by norm_num:(0:ℝ)≤2)]
  field_simp [(Real.rpow_pos_of_pos A _).ne', (Real.rpow_pos_of_pos (by norm_num:0<(2:ℝ)) _).ne'] <;>ring

set_option backward.isDefEq.respectTransparency true in
theorem shifted_zeta_series{ε:ℝ}(E:ε<0):
    Summable (fun a:ℕ=>1/((a:ℝ)+1)^(1-2*ε)) ∧
    (∑'a:ℕ,1/((a:ℝ)+1)^(1-2*ε))=∑'a:ℕ,1/(a:ℝ)^(1-2*ε):=by
  let f:ℕ→ℝ:=fun a=>1/(a:ℝ)^(1-2*ε)
  have S:Summable f:=Real.summable_one_div_nat_rpow.mpr (by linarith)
  have T:Summable (fun a=>f (a+1)):=(summable_nat_add_iff 1).2 S
  have Z:f 0=0:=by unfold f;rw [Nat.cast_zero,Real.zero_rpow (show 1-2*ε≠0 by linarith),div_zero]
  have J:=tsum_eq_zero_add' T
  rw [Z,zero_add] at J
  exact ⟨by simpa only [f,Nat.cast_add,Nat.cast_one] using T,
    by simpa only [f,Nat.cast_add,Nat.cast_one] using J.symm⟩

theorem physical_radial_tower{ε:ℝ}(E:ε<0):
    Summable (fun a:ℕ=>|radialMass ε (mirrorHalf a)|) ∧
    radialTower ε=(2:ℝ)^(1-2*ε)*radialMass ε 1*(∑'a:ℕ,1/(a:ℝ)^(1-2*ε)):=by
  have F:=shifted_zeta_series E
  have N:∀a,0≤radialMass ε (mirrorHalf a):=fun a=>integral_nonneg (radialAtom_nonneg _ _)
  constructor
  · simp_rw [abs_of_nonneg (N _),radial_tower_term]
    exact F.1.mul_left _
  · unfold radialTower
    simp_rw [radial_tower_term]
    rw [tsum_mul_left,F.2]

theorem physical_angular_tower{ε:ℝ}(E:ε<0):
    Summable (fun a:ℕ=>‖∫u:ℝ,angularAtom ε (mirrorHalf a) u‖) ∧
    angularTower ε=((ε/(1-ε)*radialTower ε:ℝ):ℂ):=by
  have S:=(physical_radial_tower E).1
  have T:∀a:ℕ,(∫u:ℝ,angularAtom ε (mirrorHalf a) u)=(ε/(1-ε)*radialMass ε (mirrorHalf a):ℝ):=
    fun a=>actual_angular_mass E.le (mirrorHalf_pos a)
  constructor
  · simp_rw [T,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact S.mul_left _
  · unfold angularTower radialTower
    simp_rw [T]
    rw [←Complex.ofReal_tsum,tsum_mul_left]

theorem first_zeta_residue:
    Tendsto (fun ε:ℝ=>(-2*ε)*(∑'a:ℕ,1/(a:ℝ)^(1-2*ε))) (𝓝[<] 0) (𝓝 1):=by
  have L:Tendsto (fun ε:ℝ=>1-2*ε) (𝓝[<] 0) (𝓝[>] 1):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by
      have F:Continuous (fun ε:ℝ=>1-2*ε):=by fun_prop
      simpa using (F.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε E
    have E0:ε<0:=E
    change 1<1-2*ε;linarith
  apply (tendsto_sub_mul_tsum_nat_rpow.comp L).congr
  intro ε
  change (1-2*ε-1)*(∑'a:ℕ,1/(a:ℝ)^(1-2*ε))=_
  ring

theorem actual_radial_residue:
    Tendsto (fun ε:ℝ=>(-2*ε)*radialTower ε) (𝓝[<] 0) (𝓝 (2*π)):=by
  have B:Continuous (fun ε:ℝ=>(2:ℝ)^(1-2*ε)):=
    (continuous_const_rpow (a:=2) (by norm_num)).comp (by fun_prop)
  have L:Tendsto (fun ε:ℝ=>(2:ℝ)^(1-2*ε)) (𝓝[<] 0) (𝓝 2):=by
    simpa using (B.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have T:=(L.mul radialBase_limit).mul first_zeta_residue
  rw [mul_one] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with ε E
  change (2:ℝ)^(1-2*ε)*radialMass ε 1*((-2*ε)*(∑'a:ℕ,1/(a:ℝ)^(1-2*ε)))=_
  rw [(physical_radial_tower E).2]
  ring

theorem actual_angular_residue:
    Tendsto (fun ε:ℝ=>((-2*ε:ℝ):ℂ)*angularTower ε) (𝓝[<] 0) (𝓝 0):=by
  have C:ContinuousAt (fun ε:ℝ=>ε/(1-ε)) 0:=continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by change 1-(0:ℝ)≠0;norm_num)
  have X:Tendsto (fun ε:ℝ=>ε/(1-ε)) (𝓝[<] 0) (𝓝 0):=by
    simpa using C.tendsto.mono_left nhdsWithin_le_nhds
  have L:=Complex.continuous_ofReal.continuousAt.tendsto.comp (X.mul actual_radial_residue)
  have T:Tendsto (fun ε:ℝ=>((ε/(1-ε)*((-2*ε)*radialTower ε):ℝ):ℂ)) (𝓝[<] 0) (𝓝 0):=by simpa only [Function.comp_def,zero_mul,Complex.ofReal_zero] using L
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with ε E
  rw [(physical_angular_tower E).2]
  push_cast;ring

#print axioms physical_radial_tower
#print axioms actual_radial_residue
#print axioms actual_angular_residue
end AdS5CFT4.Perturbative.KonishiSOv

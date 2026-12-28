import AdS5CFT4.SUSY.LightconeRealGaussEdge
import AdS5CFT4.SUSY.LightconeTwistTower
/-! Read the actual fixed-spin four-dimensional Dolan--Osborn block at
separated x and y→1. The finite-prefactor and two independently bounded
zero-balanced seeds prove subleading growth for any positive external
power. This closes the finite-primary removal input for the standard
ordinary-block positive lightcone tower theorem (including h=0 standard
constant short seed, but not negative lower half-weights). -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Complex Filter Set Blocks PositiveLightcone
open scoped Topology

theorem actual_DO_scaled_edge(δ Δ:ℝ)(l:ℕ)(D:(l:ℝ)+2≤Δ)(A:0<δ)
    (x:ℝ)(X:x∈UnitOpen):
    Tendsto (fun y:ℝ=>(1-y)^δ • dolanOsborn 0 0 (Δ:ℂ) l (x:ℂ) (y:ℂ)) (𝓝[<] 1) (𝓝 0):=by
  let h:ℝ:=(Δ-(l:ℝ)-2)/2
  let g:ℝ:=(Δ+(l:ℝ))/2
  have L:0≤h:=by dsimp [h];linarith
  have G:0≤g:=by dsimp [g];linarith [Nat.cast_nonneg (α:=ℝ) l]
  have Lc:(h:ℂ)=low (Δ:ℂ) (l:ℂ):=by simp [h,low]
  have Gc:(g:ℂ)=high (Δ:ℂ) (l:ℂ):=by simp [g,high]
  have B:=actual_scaled_seed_zero h δ L A
  have C:=actual_scaled_seed_zero g δ G A
  have Y:Tendsto (fun y:ℝ=>(y:ℂ)) (𝓝[<] (1:ℝ)) (𝓝 1):=by
    simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ)≤𝓝 1)
  have NX:(x:ℂ)-1≠0:=sub_ne_zero.mpr (by exact_mod_cast X.2.ne)
  have F:Tendsto (fun y:ℝ=>pref (x:ℂ) y) (𝓝[<] 1) (𝓝 (pref x 1)):=by
    unfold pref
    exact (Y.const_mul (x:ℂ)).div (tendsto_const_nhds.sub Y) NX
  have S:= (B.const_mul (seed 0 0 (g:ℂ) (x:ℂ))).sub (C.const_mul (seed 0 0 (h:ℂ) (x:ℂ)))
  simp only [mul_zero,sub_zero] at S
  have T:=F.mul S
  rw [mul_zero] at T
  apply T.congr'
  filter_upwards with y
  unfold dolanOsborn block alternating
  rw [←Lc,←Gc]
  simp only [Complex.real_smul]
  ring

#print axioms actual_DO_scaled_edge
end AdS5CFT4.SUSY.MarginalSpin

namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Complex Filter Set Blocks MarginalSpin
open scoped Topology Classical

/-- Actual separated ordinary block read, including its fixed physical
OPE normalization factor. At h=0 this convention uses the standard
constant shortened seed. The relation to the positive ρ sum is a
physical block-expansion input. -/
def DOBlockRead(d:PrimaryDatum):Prop:=∃c:ℂ,∀x∈UnitOpen,∀y∈UnitOpen,x≠y→
    (primaryBlock d x y:ℂ)=c*dolanOsborn 0 0 (d.dim:ℂ) d.spin x y

theorem actual_DO_subleading(d:PrimaryDatum)(D:(d.spin:ℝ)+2≤d.dim)(R:DOBlockRead d)
    (δ:ℝ)(A:0<δ):Subleading d δ:=by
  obtain ⟨c,C⟩:=R
  intro x X
  have E:∀ᶠ y:ℝ in 𝓝[<] 1,y∈Ioo x 1:=Ioo_mem_nhdsLT X.2
  have B:= (actual_DO_scaled_edge δ d.dim d.spin D A x X).const_mul c
  rw [mul_zero] at B
  have T:Tendsto (fun y:ℝ=>(((1-y)^δ*primaryBlock d x y:ℝ):ℂ)) (𝓝[<] 1) (𝓝 0):=by
    apply B.congr'
    filter_upwards [E] with y hy
    have Y:y∈UnitOpen:=⟨X.1.trans hy.1,hy.2⟩
    rw [Complex.ofReal_mul,C x X y Y hy.1.ne]
    simp only [Complex.real_smul]
    ring
  simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp T

theorem actual_DO_lightcone_twist_tower{ι:Type*}(d:ι→PrimaryDatum)
    (S:InteriorSummable (allModes d))(Δ:ℝ)(A:0<Δ)(C:Crossing (allModes d) Δ)
    (Weights:∀i,((d i).spin:ℝ)+2≤(d i).dim)(Read:∀i,DOBlockRead (d i))
    (Loc:∀M:ℝ,{i:ι|(d i).dim≤M}.Finite)
    (L:ℕ)(ε:ℝ)(E:0<ε):
    ∃i,L<(d i).spin ∧ (d i).amplitude≠0 ∧ (d i).dim-((d i).spin:ℝ)<2*Δ+ε:=
  actual_arbitrarily_high_spin d S Δ A C (fun i=>actual_DO_subleading _ (Weights i) (Read i) Δ A) Loc L ε E

#print axioms actual_DO_subleading
#print axioms actual_DO_lightcone_twist_tower
end AdS5CFT4.SUSY.PositiveLightcone

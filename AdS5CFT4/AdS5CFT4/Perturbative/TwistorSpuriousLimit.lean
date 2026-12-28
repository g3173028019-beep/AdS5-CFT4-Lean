import AdS5CFT4.Perturbative.TwistorSpuriousComponent
/-! # Actual removable spurious pole of the six-point NMHV tree ratio.
For an actual complex-differentiable transverse twistor deformation,
on the isolated spurious divisor C₀₂=0 every scalar component of the
selected six-point NMHV tree ratio has a finite limit, and its simple
residue vanishes. The derivative of the true cleared component divided
by the nonzero cofactor derivative is the finite limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Twistor
open Finset Filter
open scoped Topology
def isolated02 (z:Six):Prop:=
  ∀i j:Fin 6,i≠j→¬(i=0∧j=2)→¬(i=2∧j=0)→gale z i j≠0
theorem isolated02_row0 {z:Six} (R:isolated02 z) (l:Fin 6) (L₀:l≠0) (L₂:l≠2):
    gale z 0 l≠0:=R 0 l L₀.symm (fun H=>L₂ H.2) (by simp)
theorem isolated02_row2 {z:Six} (R:isolated02 z) (l:Fin 6) (L₀:l≠0) (L₂:l≠2):
    gale z 2 l≠0:=R 2 l L₂.symm (by simp) (fun H=>L₀ H.2)
theorem isolated02_row4 {z:Six} (R:isolated02 z):rowDenom z 4≠0:=by
  unfold rowDenom
  apply prod_ne_zero_iff.mpr
  intro l L
  exact R 4 l (mem_erase.mp L).1.symm (by simp) (by simp)
section Odd
variable {V:Type*}[AddCommGroup V][Module ℂ V]
theorem actual_spurious_finite_limit (z:ℂ→Six) (t d:ℂ)
    (H:∀i a,DifferentiableAt ℂ (fun w=>z w i a) t)
    (Gd:HasDerivAt (fun w=>gale (z w) 0 2) d t) (D:d≠0)
    (Z:gale (z t) 0 2=0) (R:isolated02 (z t)) (χ:Fin 6→Fin 4→V) (r:Reader V):
    Tendsto (fun w=>r (treeSix (z w) χ)) (𝓝[≠] t)
      (𝓝 (deriv (fun w=>r (treePole02Cleared (z w) χ)) t/d)):=by
  let N:=fun w=>r (treePole02Cleared (z w) χ)
  let G:=fun w=>gale (z w) 0 2
  let A:=fun w=>r (treeSix (z w) χ)
  have P:(pivot (z t)).det≠0:=by rw [←gale_pivot];exact R 4 5 (by decide) (by decide) (by decide)
  have N0:N t=0:=by
    unfold N
    rw [actual_treePole02_divisor (z t) P Z
      (isolated02_row0 R 1 (by decide) (by decide))
      (isolated02_row2 R 1 (by decide) (by decide)) (isolated02_row0 R) χ,map_zero]
  have ND:DifferentiableAt ℂ N t:=
    actual_clearedComponent_diff z t H χ r
      (actual_reduced_nz (z t) 0 2 (isolated02_row0 R))
      (actual_reduced_nz (z t) 2 0 (fun l L₂ L₀=>isolated02_row2 R l L₀ L₂))
      (isolated02_row4 R)
  have HN:Tendsto (fun w=>N w/(w-t)) (𝓝[≠] t) (𝓝 (deriv N t)):=by
    have E:slope N t=(fun w=>N w/(w-t)):=by funext w;rw [slope_def_field,N0,sub_zero]
    rw [←E]
    exact ND.hasDerivAt.tendsto_slope
  have HG:Tendsto (fun w=>G w/(w-t)) (𝓝[≠] t) (𝓝 d):=by
    have G0:G t=0:=Z
    have E:HasDerivAt G d t:=Gd
    have F:slope G t=(fun w=>G w/(w-t)):=by funext w;rw [slope_def_field,G0,sub_zero]
    rw [←F]
    exact E.tendsto_slope
  have Q:=HN.div HG D
  have E:(fun w=>(N w/(w-t))/(G w/(w-t)))=ᶠ[𝓝[≠] t] A:=by
    filter_upwards [HG.eventually_ne D,self_mem_nhdsWithin] with w W T
    have WT:w-t≠0:=sub_ne_zero.mpr T
    have GN:G w≠0:=fun B=>W (by rw [B,zero_div])
    have F:G w*A w=N w:=by
      have B:=congrArg r (actual_treePole02_clear (z w) χ GN)
      simpa only [map_smul,smul_eq_mul] using B
    rw [←F]
    field_simp [WT,GN]
  exact Q.congr' E
theorem actual_spurious_residue_zero (z:ℂ→Six) (t d:ℂ)
    (H:∀i a,DifferentiableAt ℂ (fun w=>z w i a) t)
    (Gd:HasDerivAt (fun w=>gale (z w) 0 2) d t) (D:d≠0)
    (Z:gale (z t) 0 2=0) (R:isolated02 (z t)) (χ:Fin 6→Fin 4→V) (r:Reader V):
    Tendsto (fun w=>(w-t)*r (treeSix (z w) χ)) (𝓝[≠] t) (𝓝 0):=by
  have E:Tendsto (fun w:ℂ=>w-t) (𝓝[≠] t) (𝓝 0):=by
    have C:Continuous (fun w:ℂ=>w-t):=continuous_id.sub continuous_const
    have T:Tendsto (fun w:ℂ=>w-t) (𝓝 t) (𝓝 (t-t)):=C.continuousAt
    rw [sub_self] at T
    exact T.mono_left nhdsWithin_le_nhds
  simpa only [zero_mul] using E.mul (actual_spurious_finite_limit z t d H Gd D Z R χ r)
end Odd
end AdS5CFT4.Perturbative.Twistor
#print axioms AdS5CFT4.Perturbative.Twistor.actual_spurious_finite_limit
#print axioms AdS5CFT4.Perturbative.Twistor.actual_spurious_residue_zero

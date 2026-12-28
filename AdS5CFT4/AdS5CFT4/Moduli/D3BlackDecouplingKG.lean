import AdS5CFT4.Moduli.D3BlackDecouplingFG
/-! Direct massive radial scalar differential operator in the
actual limiting static black-brane metric. This explicitly
identifies the leading full-D3 deformation with the genuine
5d scalar divergence, not only a formal radial polynomial.
-/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Decoupling
open Real Filter Matrix
open scoped Topology
def kgVolume(lam uH u:ℝ):ℝ:=
    sqrt |(throatStaticGram (throatL lam) u (blackf (uH^4) u)).det|
def kgRR(lam uH u:ℝ):ℝ:=
    ((throatStaticGram (throatL lam) u (blackf (uH^4) u)) 4 4)⁻¹
theorem true_kg_volume {lam uH u:ℝ}(lp:0<lam)(hp:0<uH)(hu:uH<u):
    kgVolume lam uH u=u^3/(throatL lam)^3:=
  actual_throat_volume (by unfold throatL;positivity) (hp.trans hu)
    (blackf_pos (hp.trans hu) (exterior_power hp hu))
theorem true_kg_inverse {lam uH u:ℝ}(lp:0<lam)(hp:0<uH)(hu:uH<u):
    kgRR lam uH u=Black.lapse (throatL lam) uH u:=by
  unfold kgRR throatStaticGram
  simp only [diagonal_apply,if_pos rfl,if_true]
  rw [throat_lapse lp (hp.trans hu)]
  unfold throatL
  rw [sq_sqrt (sqrt_nonneg _)]
  field_simp [(hp.trans hu).ne',(blackf_pos (hp.trans hu) (exterior_power hp hu)).ne',(sqrt_pos.mpr lp).ne'] <;>ring
def actualKGflux(lam uH u:ℝ):ℝ:=
  kgVolume lam uH u*kgRR lam uH u*deriv (leadingU lam uH) u
theorem actual_KG_divergence {lam uH u:ℝ}(lp:0<lam)(hp:0<uH)(hu:uH<u):
    deriv (actualKGflux lam uH) u/kgVolume lam uH u=
      32/(throatL lam)^2*leadingU lam uH u:=by
  have e:actualKGflux lam uH=ᶠ[𝓝 u] (fun z=>leadingFlux lam uH z/(throatL lam)^3):=by
    filter_upwards [lt_mem_nhds hu] with z hz
    unfold actualKGflux leadingFlux
    rw [true_kg_volume lp hp hz,true_kg_inverse lp hp hz,(leadingU_jet lp uH z).deriv]
    ring
  rw [(((true_leadingFlux_jet lp (hp.trans hu) uH).div_const ((throatL lam)^3)).congr_of_eventuallyEq e).deriv,
    true_kg_volume lp hp hu]
  have l:0<throatL lam:=by unfold throatL;positivity
  field_simp [l.ne',(hp.trans hu).ne'] <;>ring
#print axioms actual_KG_divergence
end AdS5CFT4.Moduli.FullBlackD3.Decoupling

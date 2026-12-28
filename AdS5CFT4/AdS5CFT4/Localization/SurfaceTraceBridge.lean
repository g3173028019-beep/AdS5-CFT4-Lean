import AdS5CFT4.Localization.SurfaceDictionary
/-! # Highest one-point gauge readout from the actual finite Levi block
The usual tree-level CPO normalization on Tr Φ^J is given. The
scalar Φ is the actual singular diagonal matrix, including zero
spectator blocks. -/
open Real Matrix Finset
noncomputable section
namespace AdS5CFT4.Localization.SurfaceTraceBridge
open SurfaceDictionary
def block (m:ℕ):Fin 2→ℕ:=![1,m]
def residue (β:ℂ):Fin 2→ℂ:=![β,0]
def normalized (m n:ℕ)(lam d:ℝ)(β:ℂ):ℂ:=
  ((sqrt 2*(2*π/sqrt lam):ℝ):ℂ)^(n+2)*
  Matrix.trace ((SurfaceGauge.phi (block m) (residue β) (d:ℂ))^(n+2))/(sqrt ((n:ℝ)+2):ℂ)
theorem gauge_actual (m n:ℕ){lam d:ℝ}(L:0<lam)(D:0<d)(β:ℂ):
    normalized m n lam d β=gauge n lam d β:=by
  unfold normalized SurfaceDictionary.gauge
  rw [SurfaceGauge.chiral]
  rw [Fin.sum_univ_two];simp [block,residue,show n+2≠0 by omega]
  push_cast
  rw [←mul_pow]
  congr 1;congr 1
  field_simp [show (sqrt 2:ℂ)≠0 by exact_mod_cast (sqrt_pos.mpr (by norm_num : 0<(2:ℝ))).ne',
    show (sqrt lam:ℂ)≠0 by exact_mod_cast (sqrt_pos.mpr L).ne',show (d:ℂ)≠0 by exact_mod_cast D.ne']
theorem physical (m n:ℕ){lam d u:ℝ}(L:0<lam)(D:0<d)(U:0<u)(θ:ℝ):
    bulk n d u θ=normalized m n lam d (ident lam u θ):=by
  rw [gauge_actual m n L D,dictionary n L D U θ]
#print axioms physical
end AdS5CFT4.Localization.SurfaceTraceBridge

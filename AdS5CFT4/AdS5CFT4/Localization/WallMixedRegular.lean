import AdS5CFT4.Localization.WallMixedSincFactor
import AdS5CFT4.Localization.WallAllSourcePhysical
/-! Genuine mixed mass/FI partition ratio for the equally spaced FI
ray, with arbitrary real mass Cartan. This is not a small-source fit. -/
noncomputable section
open Real Complex Finset Matrix
namespace AdS5CFT4.Localization.WallMixed
open WallHyper WallQuiver WallEnvelope WallRootLimit WallMassRay WallConfluent WallAllSource

def gapProd{n:ℕ}(m:E n):ℝ:=rootProd (fun i j:Fin n↦(b (π*(m j-m i)))⁻¹)

def sincProd{n:ℕ}(m:E n)(t:ℝ):ℝ:=rootProd (fun i j:Fin n↦|sinc (π*t*(m j-m i))|)

theorem root_norm{n:ℕ}(f:Fin n→Fin n→ℂ):
    ‖rootProd f‖=rootProd (fun i j↦‖f i j‖):=by unfold rootProd;simp only [norm_prod]

theorem scale_real(n:ℕ):
    rootProd (fun i j:Fin n↦(q*((j:ℝ)-(i:ℝ)))⁻¹)=WallFreeRate.value n:=by
  have J:((rootProd (fun i j:Fin n↦(q*((j:ℝ)-(i:ℝ)))⁻¹):ℝ):ℂ)=
      rootProd (fun i j:Fin n↦((q*((j:ℝ)-(i:ℝ)):ℝ):ℂ)⁻¹):=by
    unfold rootProd
    push_cast
    rfl
  exact_mod_cast J.trans (WallVacuum.scale n)

theorem delta_line{n:ℕ}(h t:ℝ):
    Δ (line n h t)=Δ (line n 0 t):=by
  have E(i j:Fin n):line n h t j-line n h t i=line n 0 t j-line n 0 t i:=by
    unfold line
    ring
  unfold Δ
  simp_rw [E]

theorem gap_line{n:ℕ}(h t:ℝ):
    gapProd (line n h t)=gapProd (line n 0 t):=by
  unfold gapProd
  apply WallVacuum.roots_congr
  intro i j _
  unfold line
  congr 3
  ring

theorem norm_line{n:ℕ}(m:E n)(M:Function.Injective m)(h:ℝ){t:ℝ}(T:0<t):
    ‖Z n m (line n h t)‖=‖Z n m (line n 0 t)‖:=by
  rw [WallClosed.quotient m _ M (line_inj h T),WallClosed.quotient m _ M (line_inj 0 T)]
  simp only [linear_det,norm_div,norm_mul,phase_norm,one_mul,delta_line]
  
theorem norm_regular{n:ℕ}(m:E n)(M:Function.Injective m)(h:ℝ){t:ℝ}(T:0<t):
    ‖Z n m (line n h t)‖=WallFreeRate.value n*gapProd m*gapProd (line n h t)*sincProd m t:=by
  rw [norm_line m M h T,regular_ratio m M T,root_norm,gap_line]
  have J:rootProd (fun i j:Fin n↦‖massPair ((j:ℝ)-(i:ℝ)) t (m i) (m j)‖)=
      rootProd (fun i j:Fin n↦(q*((j:ℝ)-(i:ℝ)))⁻¹*(b (π*(m j-m i)))⁻¹*
        (b (π*(line n 0 t j-line n 0 t i)))⁻¹*|sinc (π*t*(m j-m i))|):=by
    apply WallVacuum.roots_congr
    intro i j L
    have D:0<(j:ℝ)-(i:ℝ):=sub_pos.mpr (by exact_mod_cast (show i.val<j.val from L))
    rw [massPair_norm _ _ _ _ D]
    unfold line
    congr 3
    ring
  rw [J,product,product,product,scale_real]
  rfl

#print axioms norm_regular
end AdS5CFT4.Localization.WallMixed

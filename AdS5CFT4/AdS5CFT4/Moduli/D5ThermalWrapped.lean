import AdS5CFT4.Moduli.D3PolyakovAction
import AdS5CFT4.Localization.D5GeneralWorldsheet
/-! Selected antisymmetric thermal Wilson source as a wrapped D5
on the actual black D3 time-radial surface and internal S^4.
The induced two-metric now includes arbitrary actual local latitude
jets; the six-by-six Born-Infeld determinant and fixed electric
Routhian retain them. Reuse the independently derived angular
flux primitive, charge and S^4 tension normalization. The
Lorentzian electric field is continued along the Euclidean saddle
contour; no D5 backreaction or all coupled modes are claimed. -/
noncomputable section
namespace AdS5CFT4.Moduli.D5Thermal
open Real Matrix Set Filter Localization.D5Flux
open scoped BigOperators Topology

def g00(f L v:ℝ):ℝ:=f-L^2*v^2
def g11(f L w:ℝ):ℝ:=f⁻¹+L^2*w^2
def g01(L v w:ℝ):ℝ:=L^2*v*w

/-- Here v,w are the actual first jets ∂tΘ,∂rΘ; sphere metric
dΘ²+sin²Θ dΩ₄² is the original unit S⁵ latitude geometry. -/
def twoGram(f L v w:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
    Localization.D5GeneralWorldsheet.lorentzGram (g00 f L v) (g11 f L w) (g01 L v w)
def relativeSq(f L v w:ℝ):ℝ:=1+L^2*(f*w^2-v^2/f)
def relativeArea(f L v w:ℝ):ℝ:=sqrt (relativeSq f L v w)

theorem actual_latitude_area_sq{f L v w:ℝ}(hf:f≠0):
    g00 f L v*g11 f L w+(g01 L v w)^2=relativeSq f L v w:=by
  unfold g00 g11 g01 relativeSq
  field_simp;ring

theorem actual_latitude_gram{f L v w:ℝ}(hf:f≠0):
    -(twoGram f L v w).det=relativeSq f L v w:=by
  rw [twoGram,Localization.D5GeneralWorldsheet.gram_det,actual_latitude_area_sq hf]

def physicalSix(f L θ v w E A B C:ℝ):Matrix (Fin 2⊕Fin 4) (Fin 2⊕Fin 4) ℝ:=
    fromBlocks (Localization.D5GeneralWorldsheet.fluxBlock (g00 f L v) (g11 f L w) (g01 L v w) E)
      0 0 ((L*sin θ)^2 • sphereFour A B C)

theorem actual_six_det{f:ℝ}(hf:f≠0)(L θ v w E A B C:ℝ):
    -(physicalSix f L θ v w E A B C).det=
      (relativeSq f L v w-E^2)*L^8*(sin θ)^8*(jac A B C)^2:=by
  rw [physicalSix,Matrix.det_fromBlocks_zero₂₁,Localization.D5GeneralWorldsheet.fluxBlock,
    Matrix.det_fin_two,Matrix.det_smul,four_det]
  have H:=actual_latitude_area_sq (f:=f) (L:=L) (v:=v) (w:=w) hf
  simp only [Fintype.card_fin]
  simp
  linear_combination (L^8*(sin θ)^8*(jac A B C)^2)*H

theorem actual_DBI_density{f L v w e:ℝ}(hf:f≠0)(Lp:0<L)(h:0<relativeSq f L v w)
    (he:e∈Icc (-1:ℝ) 1)(θ A B C:ℝ)(hj:0≤jac A B C):
    sqrt (-(physicalSix f L θ v w (relativeArea f L v w*e) A B C).det)=
      L^4*relativeArea f L v w*(sin θ)^4*jac A B C*sqrt (1-e^2):=by
  have P:0≤1-e^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr he.2) (show 0≤1+e by linarith [he.1])]
  rw [actual_six_det hf,relativeArea,mul_pow,sq_sqrt h.le]
  have E:(relativeSq f L v w-relativeSq f L v w*e^2)*L^8*sin θ^8*jac A B C^2=
      (L^4)^2*(sqrt (relativeSq f L v w))^2*((sin θ)^4)^2*(jac A B C)^2*(1-e^2):=by
    rw [sq_sqrt h.le];ring
  rw [E,sqrt_mul (by positivity),sqrt_mul (by positivity),sqrt_mul (by positivity),sqrt_mul (by positivity),
    sqrt_sq (by positivity),sqrt_sq (sqrt_nonneg _),sqrt_sq (by positivity),sqrt_sq hj]

def localRouthian(f L θ v w q:ℝ):ℝ:=
    relativeArea f L v w*tension θ q

theorem actual_fixed_flux{f L θ v w:ℝ}(hf:f≠0)(h:0<relativeSq f L v w)(T:θ∈Ioo (0:ℝ) π)(q:ℝ):
    let V:=relativeArea f L v w
    let E:=V*field θ q
    HasDerivAt (Localization.D5GeneralWorldsheet.action θ V) q E ∧
      q*E-Localization.D5GeneralWorldsheet.action θ V E=localRouthian f L θ v w q:=by
  exact Localization.D5GeneralWorldsheet.routhian_exact T (sqrt_pos.mpr h) q

theorem actual_constant_latitude{f L θ:ℝ}(T:θ∈Ioo (0:ℝ) π):
    localRouthian f L θ 0 0 (balance θ)=(sin θ)^3:=by
  rw [localRouthian,relativeArea,relativeSq,saddle_tension (Ioo_subset_Icc_self T)]
  simp

theorem actual_constant_field{θ:ℝ}(T:θ∈Ioo (0:ℝ) π):
    field θ (balance θ)=cos θ:=saddle_field T

def d5Weight(L gs α θ:ℝ):ℝ:=scale L gs α*(2*Real.pi*α/L^2)*(sin θ)^3
def wrappedDiskCut(L H gs α θ ε:ℝ):ℝ:=d5Weight L gs α θ*Polyakov.probeActionCut L H α ε

theorem actual_thermal_D5_log{L H gs α lam r θ:ℝ}(Lp:0<L)(Hp:0<H)(gp:0<gs)(ap:0<α)(rp:0<r)
    (lp:0<lam)(rad:L^4=lam*α^2)(N k:ℕ)(Np:0<N)(T:θ∈Ioo (0:ℝ) π)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N)
    (fill:fraction θ=(k:ℝ)/N):
    scale L gs α*(2*Real.pi*α/L^2)*(balance θ)=k ∧
    Tendsto (fun ε=> -wrappedDiskCut L H gs α θ ε) (𝓝[>] (0:ℝ))
      (𝓝 ((N:ℝ)*Real.sqrt lam/(3*Real.pi)*(sin θ)^3)):=by
  have Q:=quantized_scale Lp gp ap rp N flux
  have NN:(N:ℝ)≠0:=by exact_mod_cast Np.ne'
  constructor
  · rw [Q.2,balance_fraction,fill,charge];field_simp
  · have E: d5Weight L gs α θ=2*(N:ℝ)/(3*Real.pi)*(sin θ)^3:=by rw [d5Weight,Q.2]
    have F:= (Polyakov.actual_classical_polyakov_log Lp Hp ap lp rad).const_mul (d5Weight L gs α θ)
    unfold wrappedDiskCut
    convert F using 1
    · congr 1;funext ε;ring
    · rw [E];congr 1;ring

#print axioms actual_six_det
#print axioms actual_DBI_density
#print axioms actual_fixed_flux
#print axioms actual_thermal_D5_log
end AdS5CFT4.Moduli.D5Thermal

import AdS5CFT4.Gauge.ThermalDilatinoUV
import AdS5CFT4.Gauge.RNDiracFluxDictionary
/-! Actual densitized Dirac current of one nonzero static ingoing
helicity component. Unlike a squared wave amplitude, the bilinear
uses the literal Lorentz Clifford time/radial adjoint. We choose
future-positive convention j^a=−ψ†γ_tγ^aψ (γ_t²=−1), hence radial
outward sign negative for the regular ingoing branch. Overall
IIB action normalization is not inferred from this spinor current. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalDilatino
open Real Matrix Complex AdS5CFT4.SUSY.SchurKK
open AdS5CFT4.Moduli.Black (lapse hawkingT)
open RNDirac (Ix gamma V2 embed time2 time_embed actual_radial_adjoint fluxBilinear)

def gram (L f r:ℝ):Matrix Ix Ix ℝ:=fun i j=>induced L f r i j

theorem gram_diagonal(L f r:ℝ):gram L f r=Matrix.diagonal (fun i=>RNDirac.eta i*(scale L f r i)^2):=by
  ext i j
  unfold gram induced viel
  simp [Matrix.diagonal,ite_mul,mul_ite]
  split_ifs <;>simp_all <;>ring

theorem actual_volume {L f r:ℝ}(hl:0<L)(hf:0<f)(hr:0<r):
    Real.sqrt (-(gram L f r).det)=(r/L)^3:=by
  have S:0<Real.sqrt f:=Real.sqrt_pos.mpr hf
  have E:(gram L f r).det= -((r/L)^3)^2:=by
    rw [gram_diagonal,Matrix.det_diagonal]
    norm_num [Fin.prod_univ_succ,RNDirac.eta,scale]
    field_simp [S.ne'] <;>ring
  rw [E,neg_neg,Real.sqrt_sq (by positivity)]

theorem rescale_flux_weight {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r):
    (r/L)^3*Real.sqrt (lapse L H r)*(rescale L H r)^2=1:=by
  have rp:=hh.trans hr
  have hf:=exterior_positive hl hh hr
  have S:0<fourth (lapse L H r):=fourth_pos hf
  have SQ:(fourth (lapse L H r))^2=Real.sqrt (lapse L H r):=Real.sq_sqrt (Real.sqrt_nonneg _)
  have O:(outer L r)^2=(L/r)^3:=by
    unfold outer
    rw [show (Real.sqrt (L/r)^3)^2=((Real.sqrt (L/r))^2)^3 by ring,Real.sq_sqrt (div_nonneg hl.le rp.le)]
  unfold rescale
  simp only [div_pow,O,SQ]
  field_simp [hl.ne',rp.ne',(Real.sqrt_pos.mpr hf).ne']

def actualRadialCurrent(L H r:ℝ)(u:Spin→ℂ):ℂ:=
  -((Real.sqrt (-(gram L (lapse L H r) r).det):ℝ):ℂ)*
    ((inverseViel L (lapse L H r) r 0 0:ℝ):ℂ)*
      ∑i:Spin,star (u i)*((gamma 4*gamma 0)*ᵥu) i

def sourceSpin(s:Fin 2)(a:ℂ):Spin→ℂ:=embed s ![a,0]

theorem source_chirality(s:Fin 2)(a:ℂ):gamma 0*ᵥsourceSpin s a=sourceSpin s a:=by
  unfold sourceSpin
  rw [RNDirac.radial_embed]
  congr 1
  ext i;fin_cases i <;>norm_num [RNDirac.radial2,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem source_flip(s:Fin 2)(a:ℂ):timeFlip (sourceSpin s a)=embed s ![0,-a]:=by
  unfold timeFlip sourceSpin
  rw [time_embed]
  congr 1
  ext i;fin_cases i <;>norm_num [time2,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem true_embedded_wave (L H r:ℝ)(s:Fin 2)(a:ℂ):
    ψ L H r (sourceSpin s a)=embed s ![(rescale L H r:ℂ)*(plus H r:ℂ)*a,-(rescale L H r:ℂ)*(minus H r:ℂ)*a]:=by
  unfold ψ χ
  rw [source_flip]
  unfold sourceSpin
  ext j
  rcases j with i|i <;>by_cases h:i=s <;>simp [embed,h,mul_assoc]

theorem actual_flux {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r)(s:Fin 2)(a:ℂ):
    actualRadialCurrent L H r (ψ L H r (sourceSpin s a))= -2*star a*a:=by
  have hf:=exterior_positive hl hh hr
  have rp:=hh.trans hr
  have P:(plus H r:ℂ)≠0:=ofReal_ne_zero.mpr (plus_pos hh hr.le).ne'
  have F:fluxBilinear ![(rescale L H r:ℂ)*(plus H r:ℂ)*a,-(rescale L H r:ℂ)*(minus H r:ℂ)*a]
       = -2*(rescale L H r:ℂ)^2*star a*a:=by
    unfold fluxBilinear
    norm_num [Complex.star_def,map_mul,map_neg,Complex.conj_ofReal]
    unfold minus
    push_cast
    try simp only [map_inv₀,Complex.conj_ofReal]
    field_simp [P] <;>ring
  have W:((r/L)^3:ℂ)*(Real.sqrt (lapse L H r):ℂ)*(rescale L H r:ℂ)^2=1:=by
    exact_mod_cast rescale_flux_weight hl hh hr
  have E:inverseViel L (lapse L H r) r 0 0=Real.sqrt (lapse L H r):=by simp [inverseViel,scale]
  rw [actualRadialCurrent,true_embedded_wave,actual_volume hl hf rp,actual_radial_adjoint,F,E]
  calc _= -2*(((r/L)^3:ℝ):ℂ)*(Real.sqrt (lapse L H r):ℂ)*(rescale L H r:ℂ)^2*star a*a:=by ring
       _= -2*star a*a:=by
         have E':(((r/L)^3:ℝ):ℂ)*(Real.sqrt (lapse L H r):ℂ)*(rescale L H r:ℂ)^2=1:=by push_cast;exact W
         calc _=(-2:ℂ)*((((r/L)^3:ℝ):ℂ)*(Real.sqrt (lapse L H r):ℂ)*(rescale L H r:ℂ)^2)*star a*a:=by ring
              _=_:=by rw [E'];ring

/-- Normalized UV amplitude a; the static inward current is nonzero
and independent of r, with ratio scale set by the true UV coefficient. -/
theorem actual_source_flux {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r)(s:Fin 2)(a:ℂ):
    actualRadialCurrent L H r (ψ L H r (sourceSpin s (a/(sourceCoefficient L H:ℂ))))=
      -2*((Real.pi*hawkingT L H/Real.sqrt 2)^3:ℝ)*star a*a:=by
  rw [actual_flux hl hh hr]
  have S:(sourceCoefficient L H:ℂ)≠0:=ofReal_ne_zero.mpr (source_pos hl hh).ne'
  have E:((sourceCoefficient L H:ℂ)⁻¹)/(sourceCoefficient L H:ℂ)=((Real.pi*hawkingT L H/Real.sqrt 2)^3:ℝ):=by
    exact_mod_cast (show (sourceCoefficient L H)⁻¹/sourceCoefficient L H=(Real.pi*hawkingT L H/Real.sqrt 2)^3 by
      rw [exact_UV_ratio hl hh,mul_comm (hawkingT L H) Real.pi])
  rw [star_div₀,←E]
  simp only [Complex.star_def,Complex.conj_ofReal]
  field_simp [S] <;>ring
#print axioms actual_volume
#print axioms actual_flux
#print axioms actual_source_flux
end AdS5CFT4.Gauge.ThermalDilatino

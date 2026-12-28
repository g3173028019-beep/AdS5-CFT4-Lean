import AdS5CFT4.Moduli.D3BIOpticalVariation

/-! Principal linearized electromagnetic waves of the same constant
parallel-field Born–Infeld background. The original constitutive
derivatives are proved above. The plane-wave Bianchi and Euler
equations eliminate the constant theta term; the remaining exact
vector identity enforces a single optical cone for both polarizations
and all spatial wave-vector directions, not only parallel/perpendicular. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld.Optics
open Real Finset

private theorem cross_sub(k p q:Vec):cross k (p-q)=cross k p-cross k q:=by
  funext i;fin_cases i <;>simp [cross,Pi.sub_apply] <;>ring
private theorem cross_scale(k p:Vec)(s:ℝ):cross k (s • p)=s • cross k p:=by
  funext i;fin_cases i <;>simp [cross,Pi.smul_apply,smul_eq_mul] <;>ring
private theorem dot_add(k p q:Vec):dot k (p+q)=dot k p+dot k q:=by
  simp [dot,Pi.add_apply];ring
private theorem dot_scale(k p:Vec)(s:ℝ):dot k (s • p)=s*dot k p:=by
  simp [dot,Pi.smul_apply,smul_eq_mul];ring
private theorem mag_scale(r s:ℝ)(p:Vec):magneticTensor r (s • p)=s • magneticTensor r p:=by
  funext i;fin_cases i <;>simp [magneticTensor,Pi.smul_apply,smul_eq_mul] <;>ring
private theorem dot_cross_zero(k p:Vec):dot k (cross k p)=0:=by simp [dot,cross];ring

def cone(r:ℝ)(k:Vec):ℝ:=(k 2)^2+((k 0)^2+(k 1)^2)/r
def normalGrad(r:ℝ)(k:Vec):Vec:=![k 0/r,k 1/r,k 2]

theorem optical_symbol_exact {r:ℝ}(rn:r≠0)(k p:Vec):
    cross k (magneticTensor r (cross k p))=
      (-cone r k) • electricTensor r p+dot k (electricTensor r p) • normalGrad r k:=by
  funext i
  fin_cases i <;>
    simp [cross,magneticTensor,electricTensor,cone,normalGrad,dot,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  <;>field_simp [rn] <;>ring

structure PlaneMode(e b:ℝ)(k:Vec)(w:ℝ)(p q:Vec):Prop where
  faraday:cross k p=w • q
  magneticGauss:dot k q=0
  electricGauss:dot k (displacementLin e b p q)=0
  ampere:cross k (magneticLin e b p q)=(-w) • displacementLin e b p q

theorem optical_gauss {e b:ℝ}{k:Vec}{w:ℝ}{p q:Vec}(M:PlaneMode e b k w p q):
    dot k (electricTensor (alpha e b) p)=0:=by
  have H:=M.electricGauss
  rwa [displacementLin,dot_add,dot_scale,M.magneticGauss,mul_zero,add_zero] at H

theorem theta_cancellation {e b:ℝ}{k:Vec}{w:ℝ}{p q:Vec}(M:PlaneMode e b k w p q):
    cross k (magneticTensor (alpha e b) q)=(-w) • electricTensor (alpha e b) p:=by
  have H:=M.ampere
  rw [magneticLin,displacementLin,cross_sub,cross_scale,M.faraday,smul_add,smul_smul,smul_smul] at H
  calc
    _=cross k (magneticTensor (alpha e b) q)-(e*b*w) • q+(e*b*w) • q:=by abel
    _=_:=by rw [H];module

theorem electricTensor_injective {r:ℝ}(rn:r≠0):Function.Injective (electricTensor r):=by
  intro p q E
  funext i
  have H:=congrFun E i
  fin_cases i
  · exact H
  · exact H
  · exact (mul_left_cancel₀ rn H)

theorem all_direction_dispersion {e b:ℝ}(ep:0<A e){k:Vec}{w:ℝ}{p q:Vec}
    (pn:p≠0)(M:PlaneMode e b k w p q):
    w^2=cone (alpha e b) k:=by
  have G:=optical_gauss M
  have H:=theta_cancellation M
  have rn:alpha e b≠0:=(alpha_pos (b:=b) ep).ne'
  have F:=optical_symbol_exact rn k p
  rw [M.faraday,mag_scale,cross_scale,H,smul_smul,G,zero_smul,add_zero] at F
  have non:electricTensor (alpha e b) p≠0:=by
    intro E
    apply pn
    apply electricTensor_injective rn
    rw [E]
    funext i;fin_cases i <;>simp [electricTensor]
  have S:=smul_left_injective ℝ non F
  linarith

/-- Conversely any Gauss-transverse electric polarization at the
single dispersion cone has a true magnetic partner satisfying both
the linearized Bianchi and Born–Infeld Euler equations, with the
original theta coupling. -/
theorem all_cone_polarizations {e b:ℝ}(ep:0<A e){k:Vec}{w:ℝ}(wn:w≠0)(p:Vec)
    (G:dot k (electricTensor (alpha e b) p)=0)(C:w^2=cone (alpha e b) k):
    PlaneMode e b k w p (w⁻¹ • cross k p):=by
  let q:=w⁻¹ • cross k p
  have F:cross k p=w • q:=by unfold q;rw [smul_smul,mul_inv_cancel₀ wn,one_smul]
  have M:dot k q=0:=by unfold q;rw [dot_scale,dot_cross_zero,mul_zero]
  refine ⟨F,M,?_,?_⟩
  · rw [displacementLin,dot_add,dot_scale,M,mul_zero,G,add_zero]
  · have H:cross k (magneticTensor (alpha e b) q)=(-w) • electricTensor (alpha e b) p:=by
      unfold q
      rw [mag_scale,cross_scale,optical_symbol_exact (alpha_pos (b:=b) ep).ne',G,zero_smul,add_zero,
        smul_smul,←C]
      have E:w⁻¹*(-w^2)= -w:=by field_simp
      rw [E]
    rw [magneticLin,displacementLin,cross_sub,cross_scale,H,F,smul_add]
    funext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp [wn] <;>ring

/-- Frequency cone is exactly the null cone of the genuine inverse
open-string metric, normalized by the local Minkowski time. -/
def covector(w:ℝ)(k:Vec):Fin 4→ℝ:=![-w,k 0,k 1,k 2]

theorem open_metric_characteristic {e b:ℝ}(ep:0<A e)(k:Vec)(w:ℝ):
    (∑i:Fin 4,openInverse e b i i*(covector w k i)^2)=0 ↔ w^2=cone (alpha e b) k:=by
  have bp:0<B b:=by unfold B;positivity
  simp [openInverse,covector,Matrix.diagonal_apply,Fin.sum_univ_four,cone,alpha]
  constructor <;> intro h
  · field_simp [ep.ne',bp.ne'] at h ⊢
    linarith
  · field_simp [ep.ne',bp.ne'] at h ⊢
    linarith

theorem optical_phase_speed_bound {e b:ℝ}(ep:0<A e){k:Vec}{w:ℝ}{p q:Vec}
    (pn:p≠0)(M:PlaneMode e b k w p q):
    w^2≤sq k:=by
  rw [all_direction_dispersion ep pn M]
  have r:=alpha_ge_one ep (b:=b)
  have rp:=alpha_pos ep (b:=b)
  unfold cone sq dot
  have A:((k 0)^2+(k 1)^2)/alpha e b≤(k 0)^2+(k 1)^2:=
    div_le_self (by positivity) r
  nlinarith

#print axioms optical_symbol_exact
#print axioms theta_cancellation
#print axioms all_direction_dispersion
#print axioms all_cone_polarizations
#print axioms open_metric_characteristic
#print axioms optical_phase_speed_bound
end AdS5CFT4.Moduli.D3BornInfeld.Optics

import Mathlib
noncomputable section
namespace AdS5CFT4.Moduli.D3WorldvolumeNullTidal
open Matrix Real Set Filter
open scoped Topology BigOperators
abbrev M:=Matrix (Fin 4) (Fin 4) ℝ
def prof(A x y:ℝ):ℝ:=A*(x^2-y^2)
theorem actual_profile(A x y:ℝ):
    HasDerivAt (fun r=>prof A r y) (2*A*x) x ∧ HasDerivAt (fun r=>2*A*r) (2*A) x ∧
    HasDerivAt (fun r=>prof A x r) (-2*A*y) y ∧ HasDerivAt (fun r=> -2*A*r) (-2*A) y:=by
  refine ⟨?_,?_,?_,?_⟩
  · apply (((hasDerivAt_pow 2 x).sub_const (y^2)).const_mul A).congr_deriv;ring
  · simpa using ((hasDerivAt_id x).const_mul (2*A))
  · apply (((hasDerivAt_const y (x^2)).sub (hasDerivAt_pow 2 y)).const_mul A).congr_deriv;ring
  · simpa using ((hasDerivAt_id y).const_mul (-2*A))
def J:M:= !![0,-1,0,0;-1,0,0,0;0,0,1,0;0,0,0,1]
def X:M:= !![0,0,1,0;0,0,0,0;-1,0,0,0;0,0,0,0]
def Y:M:= !![0,0,0,1;0,0,0,0;0,0,0,0;-1,0,0,0]
def raise(F:M):M:=J*F*J
def bil(F G:M):ℝ:=∑ i:Fin 4,∑ j:Fin 4,F i j*G i j
def R4(A:ℝ)(i j k l:Fin 4):ℝ:= -A*X i j*X k l+A*Y i j*Y k l
theorem actual_seed_curvature(A:ℝ):R4 A 0 2 0 2= -A ∧ R4 A 0 3 0 3=A:=by norm_num [R4,X,Y]
theorem actual_null_bivecs:bil X (raise X)=0 ∧ bil X (raise Y)=0 ∧ bil Y (raise X)=0 ∧ bil Y (raise Y)=0:=by
  norm_num [bil,raise,J,X,Y,Matrix.mul_apply,Fin.sum_univ_succ]
def ricci(A:ℝ):M:= -A • (Xᵀ*J*X)+A • (Yᵀ*J*Y)
theorem actual_Ricci_zero(A:ℝ):ricci A=0:=by
  ext i j;fin_cases i <;> fin_cases j <;> norm_num [ricci,J,X,Y,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
def K4(A:ℝ):ℝ:= A^2*((bil X (raise X))^2-(bil X (raise Y))^2-(bil Y (raise X))^2+(bil Y (raise Y))^2)
def K10(L z A:ℝ):ℝ:=80/L^4+(z/L)^4*K4 A
theorem actual_scalar_invariant(L z A:ℝ):K10 L z A=80/L^4:=by
  obtain ⟨hx,hxy,hyx,hy⟩:=actual_null_bivecs
  simp [K10,K4,hx,hxy,hyx,hy]
def z(L t:ℝ):ℝ:= -L^2/t
def z1(L t:ℝ):ℝ:=L^2/t^2
def z2(L t:ℝ):ℝ:= -2*L^2/t^3
theorem actual_affine_z {t:ℝ}(ht:t<0)(L:ℝ):HasDerivAt (z L) (z1 L t) t ∧ HasDerivAt (z1 L) (z2 L t) t:=by
  constructor
  · apply ((hasDerivAt_const t (-L^2)).div (hasDerivAt_id t) ht.ne).congr_deriv;unfold z1;simp only [id_eq];field_simp [ht.ne] <;>ring
  · apply ((hasDerivAt_const t (L^2)).div (hasDerivAt_pow 2 t) (pow_ne_zero _ ht.ne)).congr_deriv
    unfold z2;field_simp [ht.ne] <;>ring
theorem actual_axis_geodesic {L t:ℝ}(hL:0<L)(ht:t<0):
    0<z L t ∧
    (L^2/(z L t)^2)*(-2*z1 L t*(z1 L t/2)+(z1 L t)^2)=0 ∧
    z2 L t-2*z1 L t*(z1 L t)/(z L t)=0 ∧
    z2 L t/2-2*z1 L t*(z1 L t/2)/(z L t)=0 ∧
    z2 L t-((z1 L t)^2+2*z1 L t*(z1 L t/2))/(z L t)=0:=by
  have hp:0<z L t:=div_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_pos hL)) ht
  refine ⟨hp,?_,?_,?_,?_⟩ <;> simp only [z,z1,z2] <;> field_simp [hL.ne',ht.ne] <;> ring
def screen(L t:ℝ):ℝ:=z L t/L
theorem actual_screen {L t:ℝ}(hL:0<L)(ht:t<0):
    HasDerivAt (screen L) (z1 L t/L) t ∧
    L^2/(z L t)^2*(screen L t)^2=1 ∧
    z1 L t/L-z1 L t/(z L t)*screen L t=0:=by
  have hp:0<z L t:=div_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_pos hL)) ht
  refine ⟨((actual_affine_z ht L).1.div_const L),?_,?_⟩ <;> unfold screen <;> field_simp [hL.ne',hp.ne'] <;> ring
def tidal(L A t:ℝ):ℝ:=L^2/(z L t)^2*(-A)*(z1 L t)^2*(screen L t)^2
theorem actual_tidal_scale {L t:ℝ}(hL:0<L)(ht:t<0)(A:ℝ):t^4*tidal L A t= -A*L^4:=by
  unfold tidal screen z z1
  field_simp [hL.ne',ht.ne] <;>ring
theorem actual_finite_affine_singularity {L A b:ℝ}(hL:0<L)(hA:A≠0):¬Tendsto (tidal L A) (𝓝[<] (0:ℝ)) (𝓝 b):=by
  intro h
  have Z:Tendsto (fun t:ℝ=>t^4) (𝓝[<] (0:ℝ)) (𝓝 0):=by
    have hc:ContinuousAt (fun t:ℝ=>t^4) 0:=by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have H:Tendsto (fun t:ℝ=>t^4*tidal L A t) (𝓝[<] (0:ℝ)) (𝓝 0):=by simpa using Z.mul h
  have C:Tendsto (fun t:ℝ=>t^4*tidal L A t) (𝓝[<] (0:ℝ)) (𝓝 (-A*L^4)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Iio (0:ℝ))] with t ht
    exact (actual_tidal_scale hL ht A).symm
  have eq:=tendsto_nhds_unique H C
  exact (mul_ne_zero (neg_ne_zero.mpr hA) (pow_ne_zero _ hL.ne')) eq.symm
#print axioms actual_Ricci_zero
#print axioms actual_scalar_invariant
#print axioms actual_axis_geodesic
#print axioms actual_screen
#print axioms actual_finite_affine_singularity
end AdS5CFT4.Moduli.D3WorldvolumeNullTidal

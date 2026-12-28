import AdS5CFT4.Moduli.D3ParallelSectionLocalGrad
import AdS5CFT4.Moduli.D3ClusterCharges
/-! A true section of the original nonconstant finite-center IIB metric
tends to its isolated-throat curvature at each separated charged
center: use limits of the independently differentiated literal warp.
Flux quantization identifies the local string-curvature parameter. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Warp Real Filter Set Finset
open scoped Topology

theorem localGradient_norm {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)(e:ℝ)(y:D3Transverse):
    norm2 (localGradient P Q j e y)=e^10*norm2 (grad P Q (P j+e • y)):=by
  unfold norm2 localGradient
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  ring

theorem local_section_scaled {K:ℕ}(hk:0<K){h:ℝ}(hp:0≤h)(P:Fin K→D3Transverse)
    (Q:Fin K→ℝ)(qp:∀j,0<Q j)(j:Fin K){e:ℝ}(ep:0<e)(y:D3Transverse)
    (hy:P j+e • y∉range P):
    parallelSection h P Q (P j+e • y)=
      -(norm2 (localGradient P Q j e y))/(16*(localWarp h P Q j e y)^2*sqrt (localWarp h P Q j e y)):=by
  rw [actual_parallel_section hk hp P Q qp _ hy,localGradient_norm]
  unfold localWarp
  rw [sqrt_mul (by positivity),show e^4=(e^2)^2 by ring,sqrt_sq (by positivity)]
  have H:=multiWarp_positive hk hp P Q qp _ hy
  field_simp [ep.ne',H.ne',(sqrt_pos.mpr H).ne'] <;>ring

theorem gd_norm(C:ℝ)(y:D3Transverse)(yn:y≠0):
    norm2 (gd C y)=16*C^2/(‖y‖^2)^5:=by
  have S:transverseSq y≠0:=(transverseSq_pos yn).ne'
  unfold norm2 gd
  have E(i:Fin 6):(-4*C*y i/(transverseSq y)^3)*(-4*C*y i/(transverseSq y)^3)=
      16*C^2/(transverseSq y)^6*(y i)^2:=by field_simp [S];ring
  simp_rw [E,←mul_sum]
  change 16*C^2/(transverseSq y)^6*transverseSq y=_
  rw [transverseSq_norm]
  field_simp [(norm_pos_iff.mpr yn).ne']

theorem actual_near_section_limit {K:ℕ}(hk:0<K){h:ℝ}(hp:0≤h)
    (P:Fin K→D3Transverse)(Q:Fin K→ℝ)(qp:∀j,0<Q j)(j:Fin K)
    (sep:Function.Injective P)(y:D3Transverse)(yn:y≠0):
    Tendsto (fun e:ℝ=>parallelSection h P Q (P j+e • y)) (𝓝[>]0) (𝓝 (-1/sqrt (Q j))):=by
  have G:Tendsto (fun e:ℝ=>norm2 (localGradient P Q j e y)) (𝓝[>]0)
      (𝓝 (norm2 (gd (Q j) y))) := by
    unfold norm2
    exact tendsto_finsetSum _ (fun i _=>(localGradient_limit P Q j sep y yn i).mul
      (localGradient_limit P Q j sep y yn i))
  have H:=localWarp_limit h P Q j sep y yn
  have pos:0<Q j/‖y‖^4:=by positivity [qp j,norm_pos_iff.mpr yn]
  have Z:=G.neg.div (((H.pow 2).const_mul 16).mul H.sqrt) (by positivity:16*(Q j/‖y‖^4)^2*sqrt (Q j/‖y‖^4)≠0)
  have E:-(norm2 (gd (Q j) y))/(16*(Q j/‖y‖^4)^2*sqrt (Q j/‖y‖^4))=-1/sqrt (Q j):=by
    rw [gd_norm _ _ yn,sqrt_div (qp j).le,show ‖y‖^4=(‖y‖^2)^2 by ring,
      sqrt_sq (by positivity)]
    have qn:(Q j)≠0:=(qp j).ne'
    field_simp [qn,(norm_pos_iff.mpr yn).ne',(sqrt_pos.mpr (qp j)).ne'] <;>ring
  rw [E] at Z
  apply Z.congr'
  filter_upwards [regular_ray_eventually P j sep y yn,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he ep
  exact (local_section_scaled hk hp P Q qp j (show 0<e from ep) y he).symm

theorem local_quantized_curvature {gs α:ℝ}(gp:0<gs)(ap:0<α){m:ℕ}(mp:0<m):
    α/sqrt (d3Charge gs α m)=1/sqrt (4*π*gs*m):=by
  have H:0<4*π*gs*(m:ℝ):=by positivity
  unfold d3Charge
  rw [show 4*π*gs*α^2*(m:ℝ)=(4*π*gs*m)*α^2 by ring,sqrt_mul H.le,sqrt_sq ap.le]
  field_simp [ap.ne',(sqrt_pos.mpr H).ne']

theorem local_dimensionless_curvature {K:ℕ}(hk:0<K){h gs α:ℝ}(hp:0≤h)(gp:0<gs)(ap:0<α)
    (P:Fin K→D3Transverse)(m:Fin K→ℕ)(mp:∀j,0<m j)(j:Fin K)
    (sep:Function.Injective P)(y:D3Transverse)(yn:y≠0):
    Tendsto (fun e:ℝ=> -α*parallelSection h P (fun j=>d3Charge gs α (m j)) (P j+e • y))
      (𝓝[>]0) (𝓝 (1/sqrt (4*π*gs*(m j)))):=by
  have Q:=actual_near_section_limit hk hp P (fun j=>d3Charge gs α (m j))
    (fun j=>d3Charge_positive gp ap (mp j)) j sep y yn
  convert Q.const_mul (-α) using 2
  rw [show -α*(-1/sqrt (d3Charge gs α (m j)))=α/sqrt (d3Charge gs α (m j)) by ring,
    local_quantized_curvature gp ap (mp j)]

theorem global_lambda_local_ratio {gs:ℝ}(gp:0<gs){N m:ℕ}(Np:0<N)(mp:0<m):
    let totalCoupling:=4*π*gs*(N:ℝ)
    (1/sqrt (4*π*gs*(m:ℝ)))^2=(N:ℝ)/(totalCoupling*(m:ℝ)):=by
  dsimp
  rw [div_pow,one_pow,sq_sqrt (by positivity:0≤4*π*gs*(m:ℝ))]
  have H:0<4*π*gs*(m:ℝ):=by positivity
  field_simp [H.ne',pi_ne_zero,gp.ne',show (N:ℝ)≠0 by exact_mod_cast Np.ne',
    show (m:ℝ)≠0 by exact_mod_cast mp.ne']
  <;>ring

theorem local_small_curvature_count {K:ℕ}{gs ε:ℝ}(gp:0<gs)(ep:0<ε)
    (m:Fin K→ℕ)(mp:∀j,0<m j)
    (small:∀j,1/sqrt (4*π*gs*(m j:ℝ))≤ε):
    (K:ℝ)≤ε^2*(4*π*gs*(↑(∑j,m j):ℝ)):=by
  have H(j:Fin K):1≤ε^2*(4*π*gs*(m j:ℝ)):=by
    have pos:0<4*π*gs*(m j:ℝ):=by positivity [mp j]
    have e:=pow_le_pow_left₀ (show 0≤1/sqrt (4*π*gs*(m j:ℝ)) by positivity)
      (small j) 2
    rw [div_pow,one_pow,sq_sqrt pos.le] at e
    exact (div_le_iff₀ pos).mp e
  have e:=sum_le_sum (s:=univ) fun j _=>H j
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at e
  simp_rw [←mul_sum,Nat.cast_sum] at *
  push_cast
  simpa only [mul_assoc,←mul_sum,Nat.cast_sum] using e

#print axioms actual_near_section_limit
#print axioms local_dimensionless_curvature
#print axioms global_lambda_local_ratio
#print axioms local_small_curvature_count
end AdS5CFT4.Moduli.Multi

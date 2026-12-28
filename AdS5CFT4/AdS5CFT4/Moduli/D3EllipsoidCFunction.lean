import AdS5CFT4.Moduli.D3EllipsoidTTIR
import AdS5CFT4.Moduli.D3EllipsoidUV
import AdS5CFT4.Moduli.RGWallEinstein
import AdS5CFT4.Moduli.D3ClusterCharges
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Filter Set Finset
open scoped Topology BigOperators

def normalizedC(a:R6)(r:ℝ):ℝ:=(6/W a r)^3
lemma w_pos {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r):0<W a r:=by
  unfold W;exact sum_pos (fun i _=>eig_pos an rp i) univ_nonempty
lemma c_expression (a:R6)(r:ℝ):normalizedC a r=216/(W a r)^3:=by unfold normalizedC;ring

theorem true_einstein_c {L G r:ℝ}{a:R6}(lp:0<L)(gp:0<G)(rp:0<r)(an:∀i,0≤a i):
    RGWall.cfun G (properD L a (A L a) r)=π*L^3/(8*G)*normalizedC a r:=by
  rw [actual_A_proper lp an rp]
  unfold RGWall.cfun ARate normalizedC
  field_simp [lp.ne',gp.ne',(w_pos an rp).ne'] <;>ring

theorem true_proper_c_slope {L r:ℝ}{a:R6}(lp:0<L)(rp:0<r)(an:∀i,0≤a i):
    properD L a (normalizedC a) r=324*L*KT (bRate L a r)/(W a r)^4:=by
  have DW:DifferentiableAt ℝ (W a) r:=by
    unfold W;exact (HasDerivAt.fun_sum (u:=univ) (fun i _=>eig_jet an rp i)).differentiableAt
  have J:HasDerivAt (normalizedC a) (-648*deriv (W a) r/(W a r)^4) r:=by
    have E:normalizedC a=fun x=>216/(W a x)^3:=funext (c_expression a)
    rw [E]
    apply ((hasDerivAt_const r (216:ℝ)).div (DW.hasDerivAt.pow 3) (pow_ne_zero _ (w_pos an rp).ne')).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [(w_pos an rp).ne'] <;>ring
  calc
    _= -648*properD L a (W a) r/(W a r)^4:=by
      unfold properD;rw [J.deriv];ring
    _=_:=by rw [W_proper lp an rp,sum_b_rate_sq];unfold WRate;field_simp [lp.ne'] <;>ring

theorem true_strict_c_slope {L r:ℝ}{a:R6}(lp:0<L)(rp:0<r)(an:∀i,0≤a i)
    (neq:∃i j,a i≠a j):0<properD L a (normalizedC a) r:=by
  rw [true_proper_c_slope lp rp an]
  have H:∃ i,bRate L a r i≠0:=by
    by_contra! z
    obtain ⟨i,j,hij⟩:=neq
    have E:bRate L a r i=0:=z i
    have F:bRate L a r j=0:=z j
    have Q:eig a r i=eig a r j:=by
      unfold bRate at E F
      field_simp [lp.ne'] at E F
      linarith
    unfold eig at Q
    field_simp [(axis_pos an rp i).ne',(axis_pos an rp j).ne'] at Q
    have G:=mul_left_cancel₀ (q_pos a r).ne' Q
    unfold axis at G
    exact hij (by linarith)
  have K:0<KT (bRate L a r):=by
    obtain ⟨i,hi⟩:=H
    unfold KT
    exact sum_pos' (fun j _=>sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  exact div_pos (mul_pos (mul_pos (by norm_num) lp) K) (pow_pos (w_pos an rp) _)

theorem actual_UV_c {a:R6}(an:∀i,0≤a i):Tendsto (normalizedC a) atTop (𝓝 1):=by
  have I:Tendsto (fun r:ℝ=>(r^2)⁻¹) atTop (𝓝 0):=by
    simpa [inv_pow] using ((tendsto_inv_atTop_zero : Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0)).pow (2:ℕ))
  have E(i:Fin 6):Tendsto (fun r=>eig a r i) atTop (𝓝 1):=by
    have B:=((b0_jet a i).continuousAt.tendsto.comp I)
    rw [b0_zero] at B
    have X:Tendsto (fun r:ℝ=>exp (b0 a (r^2)⁻¹ i)) atTop (𝓝 1):=by simpa [Function.comp_def] using continuous_exp.continuousAt.tendsto.comp B
    apply X.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    rw [←actual_b0 an rp,eig_exp an rp]
  have W0:Tendsto (W a) atTop (𝓝 6):=by
    change Tendsto (fun r=>∑ i:Fin 6,eig a r i) atTop (𝓝 6)
    convert tendsto_finsetSum (univ:Finset (Fin 6)) (fun i _=>E i) using 1 <;> norm_num
  have C:ContinuousAt (fun w:ℝ=>(6/w)^3) 6:=by fun_prop (disch:=norm_num)
  change Tendsto (fun r:ℝ=>(6/W a r)^3) atTop (𝓝 1)
  simpa [Function.comp_def] using C.tendsto.comp W0

theorem actual_IR_c_scaled {a:R6}(an:∀i,0≤a i)(mp:0<mCount a)(mh:mCount a<6):
   Tendsto (fun r=>normalizedC a r/r^(6-mCount a)) (𝓝[>]0)
     (𝓝 (216/(IRcharge a*(mCount a:ℝ)^3))) :=by
  have M:0<(mCount a:ℝ):=by exact_mod_cast mp
  have J:=(tendsto_const_nhds : Tendsto (fun _:ℝ=>(216:ℝ)) (𝓝[>]0) (𝓝 216)).div
    ((q_scaled_limit an).mul ((B_limit an).pow 3)) (by positivity [IRcharge_pos an])
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hr
  have rp:0<r:=hr
  have E:r^6=r^mCount a*r^(6-mCount a):=by rw [←pow_add,show mCount a+(6-mCount a)=6 by omega]
  have D:(q a r^3/r^mCount a)*(r^2*Bsum a r)^3=q a r^3*(Bsum a r)^3*r^(6-mCount a):=by
    rw [mul_pow,show (r^2)^3=r^6 by ring,E]
    field_simp [rp.ne',pow_ne_zero _ rp.ne'] <;>ring
  change 216/((q a r^3/r^mCount a)*(r^2*Bsum a r)^3)=normalizedC a r/r^(6-mCount a)
  rw [D,c_expression,W_axis,mul_pow]
  ring

theorem actual_IR_c_zero {a:R6}(an:∀i,0≤a i)(mp:0<mCount a)(mh:mCount a<6):
    Tendsto (normalizedC a) (𝓝[>]0) (𝓝 0):=by
  have P:Tendsto (fun r:ℝ=>r^(6-mCount a)) (𝓝[>]0) (𝓝 0):=by
    have N: (6-mCount a)≠0:=by omega
    simpa [zero_pow N] using ((continuous_pow (6-mCount a)).continuousAt (x:=0)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  have J:=(actual_IR_c_scaled an mp mh).mul P
  rw [mul_zero] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r rp
  exact div_mul_cancel₀ _ (pow_ne_zero _ (show 0<r from rp).ne')

theorem continuum_vs_finite_throats {K:ℕ}{gs α G10:ℝ}(gp:0<gs)(ap:0<α)(Gp:0<G10)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(m:Fin K→ℕ)(pos:∀i,0<m i)(witness:Fin K)
    {a:R6}(an:∀i,0≤a i)(mp:0<mCount a)(mh:mCount a<6):
   Tendsto (fun r=>Multi.throatEinsteinA gs α G10 (∑j,m j)*normalizedC a r) (𝓝[>]0) (𝓝 0) ∧
      0<∑j:Fin K,Multi.throatEinsteinA gs α G10 (m j):=by
  constructor
  · simpa using (actual_IR_c_zero an mp mh).const_mul (Multi.throatEinsteinA gs α G10 (∑j,m j))
  · simp_rw [Multi.throatEinsteinA_eq gp ap Gp iib (pos _)]
    exact sum_pos' (fun j _=>by positivity) ⟨witness,mem_univ _,by have h:=pos witness;positivity⟩
#print axioms true_einstein_c
#print axioms true_proper_c_slope
#print axioms actual_UV_c
#print axioms actual_IR_c_scaled
#print axioms continuum_vs_finite_throats
end AdS5CFT4.Moduli.Ellipsoid

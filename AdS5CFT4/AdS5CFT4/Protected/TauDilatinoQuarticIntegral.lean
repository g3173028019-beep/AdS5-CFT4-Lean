import AdS5CFT4.Protected.TauDilatinoQuarticProjection
noncomputable section
namespace AdS5CFT4.Protected.TauDilatinoQuartic
open AdS5CFT4.Protected.Witten.Contact AdS5CFT4.Protected.Witten
open AdS5CFT4.Protected.DilatinoWitten (sourceC E4)
open AdS5CFT4.Protected.Witten.Contact.Four (density integrable_four)
open AdS5CFT4.Protected.Witten.Contact.Four.Derivative (pair_bound)
open MeasureTheory Set Filter Real
open scoped Topology
def k1(P:Point 4)(t:ℝ):ℝ:=Kraw 1 P.1 P.2 (axis t)
def b3(P:Point 4):ℝ:=density 3 (axis (-1)) (axis 1) (axis (-2)) (axis 2) P
def lifted(i j:ℝ)(P:Point 4):ℝ:=b3 P*(k1 P i*k1 P j)*(k1 P (-2)*k1 P 2)
lemma kpos(P:Point 4)(hz:0<P.1)(t:ℝ):0<k1 P t:=by unfold k1 Kraw;positivity
lemma kpair_bound(P:Point 4)(hz:0<P.1)(i j:ℝ)(h:i≠j):k1 P i*k1 P j≤(dist (axis i) (axis j)^2)⁻¹:=by
 have D:0<dist (axis i) (axis j)^2:=sq_pos_of_pos (dist_pos.mpr (axis_ne h))
 unfold k1 Kraw;rw [rpow_one,rpow_one,←one_div]
 apply (le_div_iff₀ D).2
 simpa [mul_comm,mul_left_comm,mul_assoc] using pair_bound hz P.2 (axis i) (axis j)
lemma lifted_L1(i j:ℝ)(h:i≠j):Integrable (lifted i j) (halfSpace 4):=by
 let M:=(dist (axis i) (axis j)^2)⁻¹*(dist (axis (-2)) (axis 2)^2)⁻¹
 have I:Integrable b3 (halfSpace 4):=integrable_four (by norm_num:1<(3:ℝ)) all_separated
 apply (I.mul_const M).mono' (by unfold lifted b3 k1 density Kraw axis;fun_prop)
 have hZ:∀ᵐ P:Point 4 ∂(halfSpace 4),0<P.1:=Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
 filter_upwards [hZ] with P hz
 have A:0≤b3 P:=(AdS5CFT4.Protected.Witten.Contact.Four.density_pos 3 (axis (-1)) (axis 1) (axis (-2)) (axis 2) hz).le
 unfold lifted
 rw [norm_of_nonneg (mul_nonneg (mul_nonneg A (mul_nonneg (kpos P hz i).le (kpos P hz j).le)) (mul_nonneg (kpos P hz (-2)).le (kpos P hz 2).le))]
 unfold M
 rw [mul_assoc]
 exact mul_le_mul_of_nonneg_left (mul_le_mul (kpair_bound P hz i j h) (kpair_bound P hz (-2) 2 (by norm_num)) (mul_nonneg (kpos P hz (-2)).le (kpos P hz 2).le) (by positivity)) A
def mac(P:Point 4):ℝ:=base P*Dq P (-1)/Dq P (-2)
def mbc(P:Point 4):ℝ:=base P*Dq P 1/Dq P (-2)
def mad(P:Point 4):ℝ:=base P*Dq P (-1)/Dq P 2
def mbd(P:Point 4):ℝ:=base P*Dq P 1/Dq P 2
def ec(P:Point 4):ℝ:=base P/Dq P (-2)
def ed(P:Point 4):ℝ:=base P/Dq P 2
lemma dens_nat(n:ℕ)(P:Point 4):density n (axis (-1)) (axis 1) (axis (-2)) (axis 2) P=P.1^(-(5:ℝ))*(P.1/Dq P (-1))^n*(P.1/Dq P 1)^n*(P.1/Dq P (-2))^n*(P.1/Dq P 2)^n:=by unfold density Kraw Dq;simp [Real.rpow_natCast]
lemma kr(P:Point 4)(t:ℝ):k1 P t=P.1/Dq P t:=by unfold k1 Kraw Dq;rw [rpow_one]
lemma shifts(P:Point 4)(hz:0<P.1):mac P=lifted 1 (-2) P ∧ mbc P=lifted (-1) (-2) P ∧ mad P=lifted 1 2 P ∧ mbd P=lifted (-1) 2 P:=by
 have H(t:ℝ):Dq P t≠0:=(Dq_pos P hz t).ne'
 unfold mac mbc mad mbd lifted base b3
 rw [show (4:ℝ)=(4:ℕ) by norm_num,show (3:ℝ)=(3:ℕ) by norm_num,dens_nat,dens_nat]
 simp_rw [kr]
 refine ⟨?_,?_,?_,?_⟩ <;>field_simp [H] <;>ring
lemma ratio_L1:Integrable mac (halfSpace 4)∧Integrable mbc (halfSpace 4)∧Integrable mad (halfSpace 4)∧Integrable mbd (halfSpace 4):=by
 have H:∀ᵐ P:Point 4 ∂(halfSpace 4),0<P.1:=Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
 exact ⟨(lifted_L1 1 (-2) (by norm_num)).congr (H.mono fun P hz=>(shifts P hz).1.symm),
 (lifted_L1 (-1) (-2) (by norm_num)).congr (H.mono fun P hz=>(shifts P hz).2.1.symm),
 (lifted_L1 1 2 (by norm_num)).congr (H.mono fun P hz=>(shifts P hz).2.2.1.symm),
 (lifted_L1 (-1) 2 (by norm_num)).congr (H.mono fun P hz=>(shifts P hz).2.2.2.symm)⟩
lemma qlower(P:Point 4)(r:ℝ):(P.2 0-r)^2≤Dq P r:=by
 unfold Dq
 rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
 have H:(∑i:Fin 4,(P.2-axis r) i^2)≥((P.2-axis r) 0)^2:=Finset.single_le_sum (s:=Finset.univ) (fun i _=>sq_nonneg ((P.2-axis r) i)) (Finset.mem_univ 0)
 simp only [PiLp.sub_apply,axis_read] at H ⊢
 linarith [sq_nonneg P.1]
lemma qsum(P:Point 4):2≤Dq P (-1)+Dq P 1:=by nlinarith only [qlower P (-1),qlower P 1,sq_nonneg (P.2 0)]
lemma ec_L1:Integrable ec (halfSpace 4):=by
 apply ((ratio_L1.1.add ratio_L1.2.1).const_mul (1/2)).mono' ((show Measurable ec from by unfold ec base density Dq Kraw axis;fun_prop).aestronglyMeasurable)
 have hZ:∀ᵐ P:Point 4 ∂(halfSpace 4),0<P.1:=Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
 filter_upwards [hZ] with P hz
 have A:0≤base P:=(AdS5CFT4.Protected.Witten.Contact.Four.density_pos 4 _ _ _ _ hz).le
 unfold ec mac mbc;rw [norm_of_nonneg (div_nonneg A (Dq_pos P hz _).le)]
 change _≤(1/2)*(base P*Dq P (-1)/Dq P (-2)+base P*Dq P 1/Dq P (-2))
 rw [show (1/2)*(base P*Dq P (-1)/Dq P (-2)+base P*Dq P 1/Dq P (-2))=(base P/Dq P (-2))*((Dq P (-1)+Dq P 1)/2) by ring]
 exact le_mul_of_one_le_right (div_nonneg A (Dq_pos P hz _).le) (by linarith [qsum P])
lemma ed_L1:Integrable ed (halfSpace 4):=by
 apply ((ratio_L1.2.2.1.add ratio_L1.2.2.2).const_mul (1/2)).mono' ((show Measurable ed from by unfold ed base density Dq Kraw axis;fun_prop).aestronglyMeasurable)
 have hZ:∀ᵐ P:Point 4 ∂(halfSpace 4),0<P.1:=Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
 filter_upwards [hZ] with P hz
 have A:0≤base P:=(AdS5CFT4.Protected.Witten.Contact.Four.density_pos 4 _ _ _ _ hz).le
 unfold ed mad mbd;rw [norm_of_nonneg (div_nonneg A (Dq_pos P hz _).le)]
 change _≤(1/2)*(base P*Dq P (-1)/Dq P 2+base P*Dq P 1/Dq P 2)
 rw [show (1/2)*(base P*Dq P (-1)/Dq P 2+base P*Dq P 1/Dq P 2)=(base P/Dq P 2)*((Dq P (-1)+Dq P 1)/2) by ring]
 exact le_mul_of_one_le_right (div_nonneg A (Dq_pos P hz _).le) (by linarith [qsum P])
lemma original_expand(P:Point 4):tensorDensity P= -(15/4)*mac P+(3/4)*mbc P-3*ec P-(1/4)*mad P-(3/4)*mbd P+3*ed P:=by
 have E:P.2 0+1=(Dq P (-1)-Dq P 1)/4+1:=by linarith only [qs P (-1) 1]
 unfold tensorDensity numerator;rw [E];unfold mac mbc mad mbd ec ed;ring
theorem original_real_L1:Integrable tensorDensity (halfSpace 4):=by
 change Integrable (fun P => tensorDensity P) (halfSpace 4)
 simp_rw [original_expand]
 exact ((((ratio_L1.1.const_mul _).add (ratio_L1.2.1.const_mul _)).sub (ec_L1.const_mul _)).sub (ratio_L1.2.2.1.const_mul _)).sub (ratio_L1.2.2.2.const_mul _) |>.add (ed_L1.const_mul _)
def flip:Point 4≃ᵐ Point 4 where
 toFun P:=(P.1,-P.2)
 invFun P:=(P.1,-P.2)
 left_inv P:=by simp
 right_inv P:=by simp
 measurable_toFun:=by change Measurable (fun P:Point 4=>(P.1,-P.2));fun_prop
 measurable_invFun:=by change Measurable (fun P:Point 4=>(P.1,-P.2));fun_prop
lemma axis_neg(t:ℝ):axis (-t)= -axis t:=by ext i;by_cases H:i=0 <;>simp [axis,EuclideanSpace.single,PiLp.single_apply,H]
lemma flip_q(P:Point 4)(t:ℝ):Dq (flip P) t=Dq P (-t):=by
 unfold Dq;change dist (-P.2) (axis t)^2+P.1^2=_
 have H:axis t= -axis (-t):=by rw [axis_neg];simp
 rw [H,dist_neg_neg]
lemma flip_base(P:Point 4):base (flip P)=base P:=by
 unfold base density Kraw
 have H(t:ℝ):dist (flip P).2 (axis t)^2+(flip P).1^2=Dq P (-t):=flip_q P t
 simp_rw [H];unfold Dq;norm_num;change _=_;simp only [flip,MeasurableEquiv.coe_mk,Equiv.coe_fn_mk];ring
lemma flip_mac(P:Point 4):mac (flip P)=mbd P:=by unfold mac mbd;rw [flip_base,flip_q,flip_q] <;>norm_num
lemma flip_mbc(P:Point 4):mbc (flip P)=mad P:=by unfold mbc mad;rw [flip_base,flip_q,flip_q] <;>norm_num
lemma flip_mad(P:Point 4):mad (flip P)=mbc P:=by unfold mad mbc;rw [flip_base,flip_q,flip_q] <;>norm_num
lemma flip_mbd(P:Point 4):mbd (flip P)=mac P:=by unfold mbd mac;rw [flip_base,flip_q,flip_q] <;>norm_num
lemma flip_ec(P:Point 4):ec (flip P)=ed P:=by unfold ec ed;rw [flip_base,flip_q] <;>norm_num
lemma flip_ed(P:Point 4):ed (flip P)=ec P:=by unfold ed ec;rw [flip_base,flip_q] <;>norm_num
theorem even_projection(P:Point 4):(tensorDensity P+tensorDensity (flip P))/2=(mbc P+mad P-9*mac P-9*mbd P)/4:=by
 rw [original_expand,original_expand,flip_mac,flip_mbc,flip_mad,flip_mbd,flip_ec,flip_ed];ring
lemma flip_measure:MeasurePreserving flip (halfSpace 4) (halfSpace 4):=by
 exact (MeasurePreserving.id _).prod (Measure.measurePreserving_neg (volume:Measure DilatinoWitten.E4))
theorem actual_integrated_quartic:(∫P,tensorDensity P ∂halfSpace 4)=
 ((∫P,mbc P ∂halfSpace 4)+(∫P,mad P ∂halfSpace 4)-9*(∫P,mac P ∂halfSpace 4)-9*(∫P,mbd P ∂halfSpace 4))/4:=by
 have H:=flip_measure.integral_comp' tensorDensity
 have I:Integrable (fun P=>tensorDensity (flip P)) (halfSpace 4):=flip_measure.integrable_comp_of_integrable original_real_L1
 have J:(∫P,(tensorDensity P+tensorDensity (flip P))/2 ∂halfSpace 4)=(∫P,tensorDensity P ∂halfSpace 4):=by
   simp_rw [div_eq_mul_inv]
   rw [integral_mul_const,integral_add original_real_L1 I,H];ring
 rw [←J];simp_rw [even_projection]
 simp_rw [div_eq_mul_inv]
 rw [integral_mul_const]
 change (∫P,((mbc+mad-(fun x=>9*mac x)) P)-9*mbd P ∂halfSpace 4)*4⁻¹=_
 rw [integral_sub ((ratio_L1.2.1.add ratio_L1.2.2.1).sub (ratio_L1.1.const_mul 9)) (ratio_L1.2.2.2.const_mul 9)]
 change ((∫P,(mbc+mad) P-9*mac P ∂halfSpace 4)-(∫P,9*mbd P ∂halfSpace 4))*4⁻¹=_
 rw [integral_sub (ratio_L1.2.1.add ratio_L1.2.2.1) (ratio_L1.1.const_mul 9)]
 change ((∫P,mbc P+mad P ∂halfSpace 4)-(∫P,9*mac P ∂halfSpace 4)-(∫P,9*mbd P ∂halfSpace 4))*4⁻¹=_
 rw [integral_add ratio_L1.2.1 ratio_L1.2.2.1,integral_const_mul,integral_const_mul]
/-- Original composite-connection coupling and canonical external
normalization are explicit historical inputs; selected oriented projection. -/
theorem projected_physical_prefactor(N:ℝ)(hN:0<N):(-8*(sourceC 4)^4)*(-3*π^2/N^2)/(4*(sourceC 4)^2)/4=54/(π^2*N^2):=by
 unfold sourceC;field_simp [pi_pos.ne',hN.ne'] <;>ring
#print axioms ratio_L1
#print axioms original_real_L1
#print axioms actual_integrated_quartic
#print axioms projected_physical_prefactor
end AdS5CFT4.Protected.TauDilatinoQuartic

import AdS5CFT4.Protected.ChargeThreeMassiveVectorVertex
import AdS5CFT4.Protected.ChargeThreeVectorMellin

/-! Independently transform the single true Δ5 exchange's position
profile on its full positive slot strip S<4 (unlike the massless
33 exchange whose common strip is S<2). Only this massive spin-one
unit kinetic propagator/current vertex is included; the physical
10d interaction coefficient and KK tensor are independent. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Vector.Massive
open Real MeasureTheory Set Filter Mellin Finset
open Witten.VectorExchange.Mixed.MellinRead
open scoped Topology

def amplitude5(p S T U:ℝ):ℝ:=p*C0 p*(T-U)/(4*(4-S))

lemma coeffs5(q:Pair33Four.Strip):mellinConstant (raised (Pair33Four.base q).w .ac)=C0 q.p/2 ∧
 mellinConstant (raised (Pair33Four.base q).w .ae)=C0 q.p/2 ∧
 mellinConstant (raised (Pair33Four.base q).w .bc)=C0 q.p/2 ∧
 mellinConstant (raised (Pair33Four.base q).w .be)=C0 q.p/2:=by
 have A:=coeff2 q.hp
 have E:=Pair22.perm_last 3 2 (q.p+1) q.p
 have F:=Pair22.perm_coeff 3 2 (q.p+1) q.p
 have G:=Pair22.perm_coeff 3 2 q.p (q.p+1)
 simp only [Mixed.coeff_matches]
 unfold Pair33Four.base Pair33Four.lowered raised Edge.incA Edge.incB Edge.incC Edge.incE
 norm_num
 exact ⟨A,E.symm.trans A,G.symm.trans (E.symm.trans A),F.symm.trans A⟩

lemma exact_relative5(n:ℕ)(q:Pair33Four.Strip)(hp:q.p=p n):
 (terms n).relative (Pair33Four.base q)=amplitude5 q.p q.S q.T q.U:=by
 obtain ⟨AB,AC,AE,BC,BE,CE⟩:=Pair33Four.physical_slots q
 obtain ⟨H,J,K,L⟩:=coeffs5 q
 unfold Pair22.Combination.relative terms
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Pair22.Term.relative]
 rw [Mixed.actual_rel_single,Mixed.actual_rel_single,Mixed.actual_rel_single,Mixed.actual_rel_single,H,J,K,L,AB,AC,AE,BC,BE,←hp]
 unfold amplitude5
 field_simp [show 4-q.S≠0 by linarith [q.hs]]
 ring

theorem actual_massive_Mellin(n:ℕ)(q:Pair33Four.Strip)(hp:q.p=p n):
 Integrable (Mixed.weighted (Pair33Four.base q) ((terms n).shapes (Pair33Four.base q).w)) pairs ∧
 (∫uv,Mixed.weighted (Pair33Four.base q) ((terms n).shapes (Pair33Four.base q).w) uv ∂pairs)=
 gammaSix (rise (Pair33Four.base q) .ab)*amplitude5 q.p q.S q.T q.U:=by
 have H:=(terms n).transform_sum (Pair33Four.base q)
 rw [exact_relative5 n q hp] at H
 exact H

def along5(p S T:ℝ):ℝ:=amplitude5 p S T (6+2*p-S-T)
theorem actual_primary5(p T:ℝ):Tendsto (fun S:ℝ=>(4-S)*along5 p S T) (𝓝[<]4)
 (𝓝 (p*C0 p/2*(T-p-1))) :=by
 let f:=fun S:ℝ=>p*C0 p*(2*T+S-6-2*p)/4
 have H:ContinuousAt f 4:=by unfold f;fun_prop
 have V:f 4=p*C0 p/2*(T-p-1):=by unfold f;ring
 rw [←V]
 apply (H.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with S hS
 change S<4 at hS
 unfold along5 amplitude5 f
 field_simp [show 4-S≠0 by linarith]
 ring

#print axioms actual_massive_Mellin
#print axioms actual_primary5
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Vector.Massive

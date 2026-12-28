import AdS5CFT4.Protected.ChargeThreeMassiveTensorPosition
import AdS5CFT4.Protected.ChargeThreeTensorMellinCoefficients

/-! True massive spin-two selected 3333 real transform, on its
independent S<4,T,U<6 positive strip. The only five double contact
marks are evaluated with their true shifted Gamma constants. The
selected primary spin-two pole follows on approaching S=4 from
within that strip, before IIB angular/canonical factors. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Tensor.Massive
open Real MeasureTheory Set Filter Mellin Finset
open Witten.VectorExchange.Mixed.MellinRead (C0)
open scoped Topology

def heavyBare6(pole z:ℝ):ℝ:=
 let d:ℝ:=(4-pole)/2
 let y:ℝ:=pole/2-z
 let e:ℝ:=(6-pole)/2
 12*C0 3/(5*d)*(3*z^2-4*z*y+3*y^2-3*d*e)

lemma coeffs6(q:Pair33Four.Strip):
 mellinConstant (raised (raised (Pair33Four.base q).w .bc) .be)=C0 q.p*(q.p+1)/(6*q.p) ∧
 mellinConstant (raised (raised (Pair33Four.base q).w .bc) .ae)=C0 q.p*(q.p+1)/(4*q.p) ∧
 mellinConstant (raised (raised (Pair33Four.base q).w .ac) .be)=C0 q.p*(q.p+1)/(4*q.p) ∧
 mellinConstant (raised (raised (Pair33Four.base q).w .ac) .ae)=C0 q.p*(q.p+1)/(6*q.p) ∧
 mellinConstant (raised (raised (Pair33Four.base q).w .ab) .ce)=C0 q.p*(q.p+1)/(4*q.p):=by
 have ⟨A,B,C,D⟩:=coeff_new q.hp
 have E:=Pair22.perm_coeff 2 4 (q.p+1) (q.p+1)
 simp only [Mixed.coeff_matches]
 unfold Pair33Four.base Pair33Four.lowered raised Edge.incA Edge.incB Edge.incC Edge.incE
 norm_num
 simp [A,B,←E]

lemma heavy_relative(q:Pair33Four.Strip)(hp:q.p=3):
 massiveTerms.relative (Pair33Four.base q)=heavyBare6 q.S ((6-q.T)/2):=by
 obtain ⟨AB,AC,AE,BC,BE,CE⟩:=Pair33Four.physical_slots q
 obtain ⟨A,B,C,D,E⟩:=coeffs6 q
 unfold massiveTerms Pair22.Combination.relative
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Pair22.Term.relative]
 rw [Mixed.actual_rel_double,Mixed.actual_rel_double,Mixed.actual_rel_double,Mixed.actual_rel_double,Mixed.actual_rel_double,A,B,C,D,E,AB,AC,AE,BC,BE,CE,hp]
 simp [Edge.mark]
 have Y:(6-q.U)/2=q.S/2-(6-q.T)/2:=by linarith [q.sum,hp]
 norm_num
 rw [Y]
 unfold heavyBare6
 field_simp [show 4-q.S≠0 by linarith [q.hs]]
 ring

theorem actual_massive_transform(q:Pair33Four.Strip)(hp:q.p=3):
 Integrable (Mixed.weighted (Pair33Four.base q) (massiveTerms.shapes (Pair33Four.base q).w)) pairs ∧
 (∫uv,Mixed.weighted (Pair33Four.base q) (massiveTerms.shapes (Pair33Four.base q).w) uv ∂pairs)=
 gammaSix (rise (Pair33Four.base q) .ab)*heavyBare6 q.S ((6-q.T)/2):=by
 have H:=massiveTerms.transform_sum (Pair33Four.base q)
 rw [heavy_relative q hp] at H
 exact H

theorem actual_primary6(z:ℝ):
 Tendsto (fun S:ℝ=>(4-S)*heavyBare6 S z) (𝓝[<]4)
 (𝓝 (12*π^2/5*(5*z^2-10*z+6))) :=by
 let f:=fun S:ℝ=>24*C0 3/5*(3*z^2-4*z*(S/2-z)+3*(S/2-z)^2-3*((4-S)/2)*((6-S)/2))
 have H:ContinuousAt f 4:=by unfold f;fun_prop
 have E:f 4=12*π^2/5*(5*z^2-10*z+6):=by unfold f C0;norm_num [Gamma_nat_eq_factorial];ring
 rw [←E]
 apply (H.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with S hS
 change S<4 at hS
 unfold f heavyBare6
 field_simp [show 4-S≠0 by linarith]
 ring

#print axioms actual_massive_transform
#print axioms actual_primary6
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Tensor.Massive

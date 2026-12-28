import AdS5CFT4.Protected.EqualScalarExchangeMellin
/-! Physical direct-channel Mellin variable S=2(x+y) of the genuine
regular scalar exchange. Its rational coefficients are propagated
through every allowed descendant by the actual Mellin recurrence;
the primary residue is a genuine one-sided limit from the common
open strip when the receiving pair admits the primary (r>s). -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
open Real Filter Witten Witten.Contact Four.Mellin
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open scoped Topology

def physicalBare(s r:ℕ)(hs:0<s)(hr:2≤r):ℕ→ℝ→ℝ
 | 0=>fun S=>mellinConstant (weights s r hs hr)/(4*(s:ℝ)^2*((s:ℝ)-S/2))
 | d+1=>fun S=>(mellinConstant (weights (s+d+1) r (by omega) hr)+
   (massSq (s+d+1)-massSq s)*physicalBare s r hs hr d S)/(4*((s+d+1:ℕ):ℝ)^2*(((s+d+1:ℕ):ℝ)-S/2))

theorem physical_variable(q:Strip)(d:ℕ):
 bare q d=physicalBare q.sCharge q.rCharge q.hs q.hr d (2*(q.x+q.y)):=by
 induction d with
 | zero=>unfold bare physicalBare atDegree abSlot;simp only [Nat.add_zero];ring
 | succ d ih=>simp only [bare,physicalBare,ih,atDegree,abSlot];ring

def primaryResidue(s r:ℕ)(hs:0<s)(hr:2≤r):ℕ→ℝ
 | 0=>mellinConstant (weights s r hs hr)/(2*(s:ℝ)^2)
 | d+1=>((((s+d+1:ℕ):ℝ)+(s:ℝ)-2)/((s+d+1:ℕ):ℝ)^2)*primaryResidue s r hs hr d

theorem primary_positive(s r:ℕ)(hs:0<s)(hr:2≤r)(d:ℕ):
 0<primaryResidue s r hs hr d:=by
 induction d with
 | zero=>
   unfold primaryResidue mellinConstant
   have H:= (weights s r hs hr).gammaNorm_pos
   have D:= (weights s r hs hr).hD
   have G:=Gamma_pos_of_pos (show 0<(weights s r hs hr).D-2 by linarith)
   positivity
 | succ d ih=>
   unfold primaryResidue
   have A:1≤(s:ℝ):=by exact_mod_cast hs
   have B:0≤(d:ℝ):=by positivity
   apply mul_pos (div_pos _ (by positivity)) ih
   push_cast
   linarith

theorem true_primary_limit(s r:ℕ)(hs:0<s)(hr:2≤r)(d:ℕ):
 Tendsto (fun S:ℝ=>(2*(s:ℝ)-S)*physicalBare s r hs hr d S)
   (𝓝[<] (2*(s:ℝ))) (𝓝 (primaryResidue s r hs hr d)):=by
 induction d with
 | zero=>
   apply tendsto_const_nhds.congr'
   filter_upwards [self_mem_nhdsWithin] with S hS
   have H:S<2*(s:ℝ):=hS
   unfold physicalBare primaryResidue
   field_simp [show (s:ℝ)≠0 by exact_mod_cast hs.ne',show (s:ℝ)-S/2≠0 by linarith]
   <;>ring
 | succ d ih=>
   let j:=s+d+1
   let k:=massSq j-massSq s
   let C:=mellinConstant (weights j r (by unfold j;omega) hr)
   have J:0<(j:ℝ)-(s:ℝ):=by unfold j;push_cast;linarith [show 0≤(d:ℝ) by positivity]
   have J0:0<(j:ℝ):=by unfold j;positivity
   have L:Tendsto (fun S:ℝ=>2*(s:ℝ)-S) (𝓝[<] (2*(s:ℝ))) (𝓝 0):=by
     have E:ContinuousAt (fun S:ℝ=>2*(s:ℝ)-S) (2*(s:ℝ)):=by fun_prop
     simpa using E.tendsto.mono_left nhdsWithin_le_nhds
   let f:=fun S:ℝ=>4*(j:ℝ)^2*((j:ℝ)-S/2)
   have D:ContinuousAt f (2*(s:ℝ)):=by unfold f;fun_prop
   have T:=((L.mul (tendsto_const_nhds (x:=C))).add ((tendsto_const_nhds (x:=k)).mul ih)).div
      (D.tendsto.mono_left nhdsWithin_le_nhds) (show f (2*(s:ℝ))≠0 by
       unfold f
       rw [show 2*(s:ℝ)/2=(s:ℝ) by ring]
       positivity)
   have F: (0*C+k*primaryResidue s r hs hr d)/f (2*(s:ℝ))=primaryResidue s r hs hr (d+1):=by
     unfold f
     simp only [primaryResidue]
     change (0*C+k*primaryResidue s r hs hr d)/(4*(j:ℝ)^2*((j:ℝ)-2*(s:ℝ)/2))=
       (((j:ℝ)+(s:ℝ)-2)/(j:ℝ)^2)*primaryResidue s r hs hr d
     unfold k
     rw [gap_formula,show 2*(s:ℝ)/2=(s:ℝ) by ring]
     field_simp [J.ne',J0.ne'] <;>ring
   change Tendsto (fun S:ℝ=>((2*(s:ℝ)-S)*C+k*((2*(s:ℝ)-S)*physicalBare s r hs hr d S))/f S)
       _ (𝓝 ((0*C+k*primaryResidue s r hs hr d)/f (2*(s:ℝ)))) at T
   rw [F] at T
   apply T.congr'
   filter_upwards [self_mem_nhdsWithin] with S _
   simp only [physicalBare]
   unfold C f k j
   ring

#print axioms physical_variable
#print axioms primary_positive
#print axioms true_primary_limit
end AdS5CFT4.Protected.Witten.MixedExchange.EqualPair

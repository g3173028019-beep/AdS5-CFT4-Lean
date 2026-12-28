import AdS5CFT4.Protected.BFWeightedResponse33
/-! Actual unit-radius AdS5 scalar exchange local response for two
external equal integer weights p, exchanged even dimension 2s, with
1 ≤ s < p. The finite downward polynomial follows from the original
Cartesian/radial Klein–Gordon product operator and is not fitted to
Mellin poles. All coefficients are real and depend on actual |ab|².
Green uniqueness is addressed separately. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
open Real Witten Witten.Contact Extreme
open AdS5CFT4.Protected.Witten.MixedExchange.BFWeighted (actual_lap_pair actual_lap_add)

def tracePair(j:ℕ)(a b:E4)(z:ℝ)(X:E4):ℝ:=leg (j:ℝ) a z X*leg (j:ℝ) b z X
def massSq(s:ℕ):ℝ:=4*(s:ℝ)*((s:ℝ)-2)
def denominator(p:ℕ)(a b:E4):ℝ:=4*(p:ℝ)^2*dist a b^2
def op(s:ℕ)(F:ℝ→E4→ℝ)(z:ℝ)(X:E4):ℝ:= -lap5 F z X+massSq s*F z X

/-- d=0 corresponds to incoming charge p=s+1; each additional
degree raises the actual pair source by one. -/
def response(s:ℕ)(a b:E4):ℕ→ℝ→E4→ℝ
 | 0=>fun z X=>(denominator s a b)⁻¹*tracePair s a b z X
 | d+1=>fun z X=>(denominator (s+d+1) a b)⁻¹*
    (tracePair (s+d+1) a b z X+(massSq (s+d+1)-massSq s)*response s a b d z X)

lemma pair_vert(j:ℕ)(a b X:E4){z:ℝ}(hz:0<z):
 ContDiffAt ℝ 2 (fun t=>tracePair j a b t X) z:=
 (smooth_vert _ _ _ hz).mul (smooth_vert _ _ _ hz)
lemma pair_horiz(j:ℕ)(a b X:E4){z:ℝ}(hz:0<z)(i:Fin 4):
 ContDiffAt ℝ 2 (onLine (tracePair j a b) z X i) 0:=
 (smooth_horiz _ _ _ hz i).mul (smooth_horiz _ _ _ hz i)
theorem response_vert(s d:ℕ)(a b X:E4){z:ℝ}(hz:0<z):
 ContDiffAt ℝ 2 (fun t=>response s a b d t X) z:=by
 induction d with
 | zero=>exact contDiffAt_const.mul (pair_vert s a b X hz)
 | succ d ih=>exact contDiffAt_const.mul ((pair_vert _ a b X hz).add (contDiffAt_const.mul ih))
theorem response_horiz(s d:ℕ)(a b X:E4){z:ℝ}(hz:0<z)(i:Fin 4):
 ContDiffAt ℝ 2 (onLine (response s a b d) z X i) 0:=by
 induction d with
 | zero=>exact contDiffAt_const.mul (pair_horiz s a b X hz i)
 | succ d ih=>exact contDiffAt_const.mul ((pair_horiz _ a b X hz i).add (contDiffAt_const.mul ih))

lemma op_scale(s:ℕ)(F:ℝ→E4→ℝ)(c z:ℝ)(X:E4):
 op s (fun w v=>c*F w v) z X=c*op s F z X:=by
 unfold op
 rw [MixedExchange.Bulk.actual_lap_scale]
 ring
lemma op_add(s:ℕ)(F G:ℝ→E4→ℝ)(z:ℝ)(X:E4)
 (hf:ContDiffAt ℝ 2 (fun t=>F t X) z)(hg:ContDiffAt ℝ 2 (fun t=>G t X) z)
 (hf':∀i,ContDiffAt ℝ 2 (onLine F z X i) 0)(hg':∀i,ContDiffAt ℝ 2 (onLine G z X i) 0):
 op s (fun w v=>F w v+G w v) z X=op s F z X+op s G z X:=by
 unfold op
 rw [actual_lap_add _ _ _ _ hf hg hf' hg']
 ring

theorem actual_basis(s j:ℕ)(a b X:E4){z:ℝ}(hz:0<z):
 op s (tracePair j a b) z X=(massSq s-massSq j)*tracePair j a b z X+
  denominator j a b*tracePair (j+1) a b z X:=by
 unfold op tracePair
 rw [actual_lap_pair _ _ _ _ _ hz]
 unfold denominator massSq
 push_cast
 ring

lemma denominator_pos{j:ℕ}(hj:0<j){a b:E4}(hab:a≠b):0<denominator j a b:=by
 unfold denominator
 have J:0<(j:ℝ):=by exact_mod_cast hj
 have Q:=dist_pos.mpr hab
 positivity

/-- Genuine all admitted integer charges, all separated insertion
pairs and real Euclidean bulk chart points. -/
theorem true_KG{s:ℕ}(hs:0<s)(d:ℕ){a b:E4}(hab:a≠b)(X:E4){z:ℝ}(hz:0<z):
 op s (response s a b d) z X=tracePair (s+d+1) a b z X:=by
 induction d with
 | zero=>
   unfold response
   rw [op_scale,actual_basis _ _ _ _ _ hz]
   simp only [sub_self,zero_mul,zero_add,Nat.add_zero]
   rw [←mul_assoc,inv_mul_cancel₀ (denominator_pos hs hab).ne',one_mul]
 | succ d ih=>
   let j:=s+d+1
   have jpos:0<j:=by unfold j;omega
   let k:=massSq j-massSq s
   change op s (fun w v=>(denominator j a b)⁻¹*(tracePair j a b w v+k*response s a b d w v)) z X=tracePair (j+1) a b z X
   rw [op_scale,op_add s (tracePair j a b) (fun w v=>k*response s a b d w v) z X
       (pair_vert _ _ _ _ hz) (contDiffAt_const.mul (response_vert _ _ _ _ _ hz))
       (fun i=>pair_horiz _ _ _ _ hz i) (fun i=>contDiffAt_const.mul (response_horiz _ _ _ _ _ hz i)),
       op_scale,actual_basis _ _ _ _ _ hz,ih]
   change (denominator j a b)⁻¹*((massSq s-massSq j)*tracePair j a b z X+
    denominator j a b*tracePair (j+1) a b z X+k*tracePair j a b z X)=_
   unfold k
   field_simp [(denominator_pos jpos hab).ne']
   ring

#print axioms response_vert
#print axioms response_horiz
#print axioms actual_basis
#print axioms true_KG
end AdS5CFT4.Protected.Witten.MixedExchange.EqualPair

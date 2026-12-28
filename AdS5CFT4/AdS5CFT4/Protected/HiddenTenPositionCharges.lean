import AdS5CFT4.Protected.HiddenTenPhysicalSeed

/-! Physical position-space differentiation of the D_2422 seed
in the original ordered pair distances, before converting to
cross-ratios. 2233 has the unique (34) marked distance; each 3333
perfect matching has one denominator edge and one non-denominator
edge. The actual derivatives give raised projective D integrals,
not only formal polynomial multipliers. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen
open Real MeasureTheory Filter Set
open AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open AdS5CFT4.Protected.Witten.Contact.Four
open scoped Classical Topology

def positionWith(w:Wt)(n:ℕ)(q:Dist):ℝ:= -J w n q/seedDen q
def denEdge(e:Edge):Prop:=e=1∨e=3∨e=4
def otherEdge(e:Edge):Prop:=e=0∨e=2∨e=5

lemma den_pos(q:Dist)(P:∀e,0<q e):0<seedDen q:=by unfold seedDen;exact mul_pos (mul_pos (P 4) (P 3)) (P 1)
lemma seedWt_pos(i:Vertex):0<seedWt i:=by fin_cases i <;>decide
lemma raisedWt_pos(w:Wt)(W:∀i,0<w i)(e:Edge)(i:Vertex):0<raisedWeight w e i:=by unfold raisedWeight;have h:=W i;omega

lemma den_shift(q:Dist)(m:Edge)(P:∀e,0<q e)(H:denEdge m)(s:ℝ):
 seedDen (shiftDistance q m s)=seedDen q*(1-s/q m):=by
 rcases H with h|h|h <;>subst m <;>simp [seedDen,shiftDistance]
 all_goals field_simp [(P 1).ne',(P 3).ne',(P 4).ne'] <;>ring
lemma den_other(q:Dist)(l:Edge)(H:otherEdge l)(s:ℝ):
 seedDen (shiftDistance q l s)=seedDen q:=by
 rcases H with h|h|h <;>subst l <;>simp [seedDen,shiftDistance]

theorem actual_first_den(w:Wt)(W:∀i,0<w i)(n:ℕ)(q:Dist)(P:∀e,0<q e)(m:Edge)(H:denEdge m)
 (I:Integrable (projectiveDensity w n q) triples):
 HasDerivAt (fun s=>positionWith w n (shiftDistance q m s))
    (-(J (raisedWeight w m) (n+1) q+J w n q/q m)/seedDen q) 0:=by
 have F:HasDerivAt (fun s=>J w n (shiftDistance q m s)) (J (raisedWeight w m) (n+1) q) 0:=
  (actual_distance_derivative w W n q P m I).2
 have D:HasDerivAt (fun s=>seedDen (shiftDistance q m s)) (-(seedDen q/q m)) 0:=by
  simp_rw [den_shift q m P H]
  convert (((hasDerivAt_id (0:ℝ)).div_const (q m)).const_sub 1).const_mul (seedDen q) using 1
  · funext s;dsimp <;> ring
  · ring
 have Z:seedDen (shiftDistance q m 0)≠0:=by rw [den_shift q m P H];simpa using (den_pos q P).ne'
 have A:=F.neg.div D Z
 have E:shiftDistance q m 0=q:=by funext i;simp [shiftDistance]
 convert A using 1
 · rfl
 · simp only [Pi.neg_apply,E]
   field_simp [(den_pos q P).ne',(P m).ne'] <;>ring

theorem actual_first_other(w:Wt)(W:∀i,0<w i)(n:ℕ)(q:Dist)(P:∀e,0<q e)(l:Edge)(H:otherEdge l)
 (I:Integrable (projectiveDensity w n q) triples):
 HasDerivAt (fun s=>positionWith w n (shiftDistance q l s))
    (positionWith (raisedWeight w l) (n+1) q) 0:=by
 have F:HasDerivAt (fun s=>J w n (shiftDistance q l s)) (J (raisedWeight w l) (n+1) q) 0:=
  (actual_distance_derivative w W n q P l I).2
 unfold positionWith
 simp_rw [den_other q l H]
 exact F.neg.div_const _

theorem actual_2233_position(q:Dist)(P:∀e,0<q e)(I:Integrable (projectiveDensity seedWt 4 q) triples):
 HasDerivAt (fun s=>hiddenPositionSeed (shiftDistance q 1 s))
   (-(J (raisedWeight seedWt 1) 5 q+J seedWt 4 q/q 1)/seedDen q) 0:=
 actual_first_den seedWt seedWt_pos 4 q P 1 (Or.inl rfl) I

/-- Local actual mixed derivative for one perfect matching. The
pointwise first derivative identity is required on a neighborhood
of the original q, which is ensured by the small-distance L1
lemma in the subsequent physical closure. -/
theorem actual_mixed_matching(q:Dist)(P:∀e,0<q e)(m l:Edge)(Hm:denEdge m)(Hl:otherEdge l)
 (I:Integrable (projectiveDensity seedWt 4 q) triples)
 (E:∀ᶠ s:ℝ in 𝓝 0,
    (∀j,0<shiftDistance q m s j)∧Integrable (projectiveDensity seedWt 4 (shiftDistance q m s)) triples):
 HasDerivAt (fun s=>deriv (fun t=>hiddenPositionSeed (shiftDistance (shiftDistance q m s) l t)) 0)
   (-(J (raisedWeight (raisedWeight seedWt l) m) 6 q+
       J (raisedWeight seedWt l) 5 q/q m)/seedDen q) 0:=by
 have R:Integrable (projectiveDensity (raisedWeight seedWt l) 5 q) triples:=
  (actual_distance_derivative seedWt seedWt_pos 4 q P l I).1
 have T:=actual_first_den (raisedWeight seedWt l) (raisedWt_pos seedWt seedWt_pos l) 5 q P m Hm R
 have F:(fun s=>deriv (fun t=>hiddenPositionSeed (shiftDistance (shiftDistance q m s) l t)) 0)=ᶠ[𝓝 (0:ℝ)]
  (fun s=>positionWith (raisedWeight seedWt l) 5 (shiftDistance q m s)):=by
  filter_upwards [E] with s Hs
  exact (actual_first_other seedWt seedWt_pos 4 (shiftDistance q m s) Hs.1 l Hl Hs.2).deriv
 exact T.congr_of_eventuallyEq F

theorem shifted_positive(q:Dist)(P:∀e,0<q e)(m:Edge)(s:ℝ)(H:s<q m/2):
 ∀e,0<shiftDistance q m s e:=by
 intro e
 by_cases T:e=m
 · subst e
   simp [shiftDistance]
   linarith [P m]
 · simpa [shiftDistance,T] using P e

lemma shifted_L1(w:Wt)(n:ℕ)(q:Dist)(P:∀e,0<q e)(m:Edge)(s:ℝ)
 (I:Integrable (projectiveDensity w n q) triples)
 (H:s∈Ioo (-(q m)/2) (q m/2)):
 Integrable (projectiveDensity w n (shiftDistance q m s)) triples:=by
 have Z:0<q m:=P m
 have S:s∈Ioo (-1/(2*(q m)⁻¹)) (1/(2*(q m)⁻¹)):=by
  rw [show 1/(2*(q m)⁻¹)=q m/2 by field_simp [Z.ne'],
      show -1/(2*(q m)⁻¹)= -(q m)/2 by field_simp [Z.ne']]
  exact H
 apply ((I.norm).const_mul ((2:ℝ)^(n+1))).mono'
 · apply Measurable.aestronglyMeasurable
   unfold projectiveDensity weight Qpos pairParam param
   fun_prop
 · filter_upwards [cone_ae] with t ht
   rw [factor_affine w n q P m s t ht,affineKernel,Real.norm_eq_abs,abs_div]
   have A:=affine_lower (inv_pos.mpr Z) (relative_bound q P m t ht) S
   have B:0<(1-s*relative q m t):=lt_of_lt_of_le (by norm_num) A
   rw [abs_of_nonneg (pow_nonneg B.le _)]
   calc _≤ |projectiveDensity w n q t|/((1/2:ℝ)^(n+1)):=
     div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos (by norm_num) _) (pow_le_pow_left₀ (by positivity) A _)
        _=_:=by rw [Real.norm_eq_abs,one_div,inv_pow,div_inv_eq_mul];ring

theorem actual_mixed_closed(q:Dist)(P:∀e,0<q e)(m l:Edge)(Hm:denEdge m)(Hl:otherEdge l)
 (I:Integrable (projectiveDensity seedWt 4 q) triples):
 HasDerivAt (fun s=>deriv (fun t=>hiddenPositionSeed (shiftDistance (shiftDistance q m s) l t)) 0)
   (-(J (raisedWeight (raisedWeight seedWt l) m) 6 q+J (raisedWeight seedWt l) 5 q/q m)/seedDen q) 0:=by
 apply actual_mixed_matching q P m l Hm Hl I
 have Z:0<q m/2:=div_pos (P m) (by norm_num)
 filter_upwards [Ioo_mem_nhds (show -(q m)/2<0 by linarith) Z] with s hs
 exact ⟨shifted_positive q P m s hs.2,shifted_L1 seedWt 4 q P m s I hs⟩

def markedMixed(q:Dist)(m l:Edge):ℝ:=
 -(J (raisedWeight (raisedWeight seedWt l) m) 6 q+J (raisedWeight seedWt l) 5 q/q m)/seedDen q
def actualMixedCoefficient(q:Dist)(m l:Edge):ℝ:=
 deriv (fun s=>deriv (fun t=>hiddenPositionSeed (shiftDistance (shiftDistance q m s) l t)) 0) 0

/-- Original coefficient of a1a2a3a4 at the hidden position seed.
The three matching terms are *actual mixed derivatives* of the seed,
and polynomial in the three R-edge products. No overlapping
higher pair contributions survive the checked charge selectors. -/
theorem actual_3333_position(q:Dist)(P:∀e,0<q e)(I:Integrable (projectiveDensity seedWt 4 q) triples)(y:Edge→ℝ):
 y 0*y 1*actualMixedCoefficient q 1 0+
 y 2*y 3*actualMixedCoefficient q 3 2+
 y 4*y 5*actualMixedCoefficient q 4 5=
 y 0*y 1*markedMixed q 1 0+y 2*y 3*markedMixed q 3 2+y 4*y 5*markedMixed q 4 5:=by
 unfold actualMixedCoefficient markedMixed
 rw [(actual_mixed_closed q P 1 0 (Or.inl rfl) (Or.inl rfl) I).deriv,
     (actual_mixed_closed q P 3 2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) I).deriv,
     (actual_mixed_closed q P 4 5 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) I).deriv]

#print axioms actual_3333_position
#print axioms actual_2233_position
#print axioms actual_mixed_matching
end AdS5CFT4.Protected.HiddenTen

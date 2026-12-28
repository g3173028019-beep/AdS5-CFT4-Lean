import AdS5CFT4.SUSY.FullMixedCharge
import AdS5CFT4.Perturbative.HarmonicFullAction
/-! Bind the all-length finite-color Cartan charge theorem
to the actual harmonic angular transition labels. The
physical signed oscillator coefficient is accepted only
at the same per-site species multiset; individual phases
do not change total occupation. This proves the grading
for any literal phase read, without claiming every
uncomputed phase or density Hermiticity. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open AdS5CFT4.Perturbative.HarmonicCut
open BigOperators
def speciesSum(w:List Leg)(q:Species→ℂ):ℂ:=(w.map (fun p=>q p.2)).sum
theorem same_species(w:List Leg)(y:Sites)(h:w.length=y.length):
 (reassign w y).map Prod.snd=w.map Prod.snd:=by
 induction w generalizing y with
 | nil=>simp [reassign]
 | cons x w I=>
   cases y with
   | nil=>simp at h
   | cons b y=>
     simp only [reassign,List.zipWith_cons_cons,List.map_cons]
     exact congrArg (List.cons x.2) (I y (by simpa using h))
theorem unchanged_speciesSum(w:List Leg)(y:Sites)(h:w.length=y.length)(q:Species→ℂ):
 speciesSum (reassign w y) q=speciesSum w q:=by
 unfold speciesSum
 have H:=congrArg (fun t:List Species=>(t.map q).sum) (same_species w y h)
 simpa only [List.map_map,Function.comp_def] using H
def pairWord{K L:ℕ}(letters:Label K L→List Species)(u:LPair K L):List Leg:=
 (letters u.1).map (fun a=>(false,a))++(letters u.2).map (fun a=>(true,a))
def physicalCharge{K L:ℕ}(q:Species→ℂ)(offset:ℂ)(letters:Label K L→List Species)(a:Label K L):ℂ:=
 offset+((letters a).map q).sum
lemma pair_species{K L:ℕ}(q:Species→ℂ)(z:ℂ)(letters:Label K L→List Species)(u:LPair K L):
 pairCharge (physicalCharge q z letters) u=2*z+speciesSum (pairWord letters u) q:=by
 simp [pairCharge,physicalCharge,pairWord,speciesSum,List.sum_append,List.map_map,Function.comp_def]
 ring
theorem actual_selection_word{K L:ℕ}(q:Species→ℂ)(z:ℂ)(letters:Label K L→List Species)
 (u v:LPair K L)(y:Sites)(H:y∈choices (pairWord letters v).length)
 (E:(reassign (pairWord letters v) y).Perm (pairWord letters u)):
 pairCharge (physicalCharge q z letters) u=pairCharge (physicalCharge q z letters) v:=by
 rw [pair_species,pair_species]
 have M:=unchanged_speciesSum (pairWord letters v) y (size_choice _ y H).symm q
 have R:speciesSum (reassign (pairWord letters v) y) q=speciesSum (pairWord letters u) q:=
  (E.map (fun p:Leg=>q p.2)).sum_eq
 rw [←R,M]
def taggedDensity{K L:ℕ}(letters:Label K L→List Species)
 (readPhase:List Leg→List Leg→ℂ)(u v:LPair K L):ℂ:=by
 classical
 exact ((choices (pairWord letters v).length).map (fun y=>
  if (reassign (pairWord letters v) y).Perm (pairWord letters u) ∧ physical (reassign (pairWord letters v) y)
  then (angularCoeff (leftMoves (pairWord letters v) y) (rightMoves (pairWord letters v) y) (stay (pairWord letters v) y):ℂ) *
    readPhase (reassign (pairWord letters v) y) (pairWord letters u)
  else 0)).sum
theorem actual_angular_selection{K L:ℕ}(q:Species→ℂ)(z:ℂ)(letters:Label K L→List Species)
 (readPhase:List Leg→List Leg→ℂ)(u v:LPair K L)
 (H:pairCharge (physicalCharge q z letters) u≠pairCharge (physicalCharge q z letters) v):
 taggedDensity letters readPhase u v=0:=by
 classical
 unfold taggedDensity
 have T(y:Sites)(hy:y∈choices (pairWord letters v).length):
   ¬((reassign (pairWord letters v) y).Perm (pairWord letters u)∧physical (reassign (pairWord letters v) y)):=by
   intro E;exact H (actual_selection_word q z letters u v y hy E.1)
 have E:(choices (pairWord letters v).length).map (fun y=>
  if (reassign (pairWord letters v) y).Perm (pairWord letters u) ∧ physical (reassign (pairWord letters v) y)
  then (angularCoeff (leftMoves (pairWord letters v) y) (rightMoves (pairWord letters v) y) (stay (pairWord letters v) y):ℂ) *
    readPhase (reassign (pairWord letters v) y) (pairWord letters u)
  else 0)= (choices (pairWord letters v).length).map (fun _=> (0:ℂ)):=by
  apply List.map_congr_left;intro y hy
  simp [T y hy]
 rw [E]
 simp
theorem actual_angular_charge_preserved{K L N:ℕ}(q:Species→ℂ)(z:ℂ)(letters:Label K L→List Species)
 (readPhase:List Leg→List Leg→ℂ)(w:Mix K L N)(e:ℂ)
 (E:chargeOp (physicalCharge q z letters) w=e • w):
 chargeOp (physicalCharge q z letters) (H (taggedDensity letters readPhase) w)=e • H (taggedDensity letters readPhase) w:=
 sector_preserved _ _ (actual_angular_selection q z letters readPhase) w e E
#print axioms same_species
#print axioms actual_angular_selection
#print axioms actual_angular_charge_preserved
end AdS5CFT4.SUSY.FullMixed

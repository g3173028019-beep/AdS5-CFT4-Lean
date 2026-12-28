import AdS5CFT4.Perturbative.TwoLoopSpinBitRouting

/-! # The physical trace evaluation of the enumerated two-loop routings

A packet is evaluated in the actual finite-matrix polynomial algebra,
not as a basis of freely independent traces. Normalization uses only
cyclic rotation and commutative multiplication of trace factors.
Singleton packets vanish only if the evaluation kills Tr X and Tr Z.
Coefficients are finite Laurent numerators (before division by N²).
-/
namespace AdS5CFT4.Perturbative.TwoLoopSpinBit
open TraceCut
variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

noncomputable def evalPacket (φ : Pol ι R→+*S) (p : Packet) : S :=
  (p.map (fun w=>φ (obs w))).prod

theorem eval_insert (φ : Pol ι R→+*S) (u : Word) (p : Packet) :
    evalPacket φ (insertWord u p)=φ (obs u)*evalPacket φ p := by
  induction p with
  | nil => simp [insertWord,evalPacket]
  | cons v p ih =>
    unfold insertWord
    split
    · simp [evalPacket]
    · simp only [evalPacket,List.map_cons,List.prod_cons] at ih ⊢
      rw [ih]
      ring

theorem eval_sort (φ : Pol ι R→+*S) (p : Packet) :
    evalPacket φ (sortWords p)=evalPacket φ p := by
  induction p with
  | nil=>rfl
  | cons u p ih=>rw [sortWords,eval_insert,ih];rfl

theorem eval_normalize (φ : Pol ι R→+*S) (p : Packet) :
    evalPacket φ (normalize p)=evalPacket φ p := by
  rw [normalize,eval_sort]
  induction p with
  | nil=>rfl
  | cons u p ih=>
    simp only [List.map_cons,evalPacket,List.prod_cons] at ih ⊢
    rw [canon,best_obs,ih]

def hasSingleton (p : Packet) : Bool := p.any (fun w=>w.length=1)

theorem singleton_zero (φ : Pol ι R→+*S) (H : ∀ f : Bool,φ (obs [f])=0)
    (p : Packet) (h : hasSingleton p=true) : evalPacket φ p=0 := by
  induction p with
  | nil => simp [hasSingleton] at h
  | cons w p ih =>
    simp only [hasSingleton,List.any_cons,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h|h
    · have E : ∃ f : Bool,w=[f] := by
        cases w with
        | nil => simp at h
        | cons f w =>
          cases w with
          | nil => exact ⟨f,rfl⟩
          | cons z w => simp at h
      obtain ⟨f,rfl⟩:=E
      simp [evalPacket,H]
    · change φ (obs w)*evalPacket φ p=0
      rw [ih h,mul_zero]

abbrev Key := Nat×Packet
abbrev Term := Key×ℤ

def mkTerm (s : Word) (g : Links) (power : Nat) (coeff : ℤ) : Term :=
  ((power,packetWords s g),coeff)

def tripleTerms (s : Word) (g : Links) (t : Nat×Nat×Nat) : List Term :=
  let k:=t.1
  let l:=t.2.1
  let m:=t.2.2
  let link:=twoLinks g k l m
  let p:=loops g k l m
  [mkTerm (flavorSwap s l m) link p 4,
   mkTerm (flavorSwap s k l) link p 4,
   mkTerm (flavorSwap s k m) link p (-2),
   mkTerm s link p (-6)]

/-- This is the literal numerator N² H₄ of the source (3.7):
2(2P_lm+2P_kl−P_km−3) for every triple, with the two color reconnections. -/
def rawTerms (s : Word) (g : Links) : List Term :=
  (triples g.length).flatMap (tripleTerms s g)

def normalizeTerm (t : Term) : Term := ((t.1.1,normalize t.1.2),t.2)

def activeTerms (s : Word) (g : Links) : List Term :=
  ((rawTerms s g).map normalizeTerm).filter (fun t=> !(hasSingleton t.1.2))

noncomputable def evalKey (φ : Pol ι R→+*S) (n : S) (k : Key) :=
  n^k.1*evalPacket φ k.2

noncomputable def evalTerm (φ : Pol ι R→+*S) (n : S) (t : Term) :=
  (t.2:S)*evalKey φ n t.1

noncomputable def evalSum (φ : Pol ι R→+*S) (n : S) (ts : List Term) :=
  (ts.map (evalTerm φ n)).sum

theorem eval_normTerm (φ : Pol ι R→+*S) (n : S) (t : Term) :
    evalTerm φ n (normalizeTerm t)=evalTerm φ n t := by
  simp [evalTerm,evalKey,normalizeTerm,eval_normalize]

theorem eval_normalized (φ : Pol ι R→+*S) (n : S) (ts : List Term) :
    evalSum φ n (ts.map normalizeTerm)=evalSum φ n ts := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    simp only [evalSum,List.map_cons,List.sum_cons] at ih ⊢
    rw [eval_normTerm,ih]

theorem eval_active (φ : Pol ι R→+*S) (H : ∀ f : Bool,φ (obs [f])=0) (n : S) (ts : List Term) :
    evalSum φ n (ts.filter (fun t=> !(hasSingleton t.1.2)))=evalSum φ n ts := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    cases h : hasSingleton t.1.2
    · simp [evalSum] at ih
      simp [List.filter_cons,h,evalSum,ih]
    · have Z:=singleton_zero φ H _ h
      have E : evalTerm φ n t=0 := by simp [evalTerm,evalKey,Z]
      simp [evalSum] at ih
      simp [List.filter_cons,h,evalSum,E,ih]

def addTerm (t : Term) : List Term→List Term
  | []=>[t]
  | u::us=>if t.1=u.1 then
      if t.2+u.2=0 then us else (u.1,t.2+u.2)::us
    else u::addTerm t us

def collectTerms : List Term→List Term
  | []=>[]
  | t::ts=>addTerm t (collectTerms ts)

theorem eval_addTerm (φ : Pol ι R→+*S) (n : S) (t : Term) (ts : List Term) :
    evalSum φ n (addTerm t ts)=evalTerm φ n t+evalSum φ n ts := by
  induction ts with
  | nil=>simp [addTerm,evalSum]
  | cons u us ih=>
    by_cases h : t.1=u.1
    · by_cases z : t.2+u.2=0
      · simp only [addTerm,h,if_true,z,evalSum,List.map_cons,List.sum_cons,evalTerm]
        have Z : (t.2:S)+(u.2:S)=0 := by
          simpa only [Int.cast_add,Int.cast_zero] using congrArg (fun a : ℤ=>(a:S)) z
        rw [←add_assoc,←add_mul,Z,zero_mul,zero_add]
      · simp only [addTerm,h,if_true,z,if_false,evalSum,List.map_cons,List.sum_cons,evalTerm,
          Int.cast_add]
        ring
    · simp only [addTerm,h,if_false,evalSum,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      ring

theorem eval_collect (φ : Pol ι R→+*S) (n : S) (ts : List Term) :
    evalSum φ n (collectTerms ts)=evalSum φ n ts := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>rw [collectTerms,eval_addTerm,ih];rfl

def measuredTerms (s : Word) (g : Links) : List Term :=
  collectTerms (activeTerms s g)

theorem raw_to_measured (φ : Pol ι R→+*S) (H : ∀ f : Bool,φ (obs [f])=0) (n : S)
    (s : Word) (g : Links) :
    evalSum φ n (rawTerms s g)=evalSum φ n (measuredTerms s g) := by
  rw [measuredTerms,eval_collect,activeTerms,eval_active φ H,eval_normalized]

end AdS5CFT4.Perturbative.TwoLoopSpinBit

#print axioms AdS5CFT4.Perturbative.TwoLoopSpinBit.raw_to_measured

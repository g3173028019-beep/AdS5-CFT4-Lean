import AdS5CFT4.Perturbative.BMNCutLists
import AdS5CFT4.Perturbative.TracelessVertex

/-! # Checkable double-trace cut certificates

Canonical representatives only use cyclic rotation and commutativity of the
two scalar trace factors. Singleton traces may be discarded only upon an
explicit traceless functional. The remaining condition is a permutation of
finite lists of actual cut multiplicities, checked in the Lean kernel. -/
namespace AdS5CFT4.Perturbative.TraceCut
set_option linter.unusedSimpArgs false
variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

def rot : Word → Word | [] => [] | x::w=>w++[x]
def code (w : Word) := w.foldl (fun a b=>2*a+if b then 1 else 0) 1
def best : ℕ → Word → Word
  | 0,w => w
  | n+1,w => let v:=best n (rot w); if code w≤code v then w else v
def canon (w : Word) := best w.length w

theorem obs_rot (w : Word) : (obs (rot w) : Pol ι R)=obs w := by
  cases w with
  | nil => rfl
  | cons a w => exact (obs_rotate [a] w).symm

theorem best_obs (n : ℕ) (w : Word) : (obs (best n w):Pol ι R)=obs w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => unfold best;dsimp only;split <;> first | rfl | exact (ih _).trans (obs_rot _)

abbrev Diagram := Word×Word
def pack (u v : Word) : Diagram :=
  if code (canon u)≤code (canon v) then (canon u,canon v) else (canon v,canon u)
noncomputable def prodObs (φ : Pol ι R →+* S) (p : Diagram) := φ (obs p.1)*φ (obs p.2)
noncomputable def bag (φ : Pol ι R →+* S) (l : List Diagram) := (l.map (prodObs φ)).sum

theorem actual_pack (φ : Pol ι R →+* S) (u v : Word) :
    prodObs φ (pack u v)=φ (obs u)*φ (obs v) := by
  unfold pack;split <;> simp [prodObs,canon,best_obs,mul_comm]

theorem bag_append (φ : Pol ι R →+* S) (p q : List Diagram) : bag φ (p++q)=bag φ p+bag φ q := by
  simp [bag,List.sum_append]
theorem bag_cons (φ : Pol ι R →+* S) (u v : Word) (l : List Diagram) :
    bag φ (pack u v::l)=φ (obs u)*φ (obs v)+bag φ l := by simp [bag,actual_pack]
theorem bag_eq_of_perm (φ : Pol ι R →+* S) (p q : List Diagram) (h : p.Perm q) : bag φ p=bag φ q :=
  (h.map (prodObs φ)).sum_eq

def draw (f g : Bool) : List Cut → List Diagram
  | []=>[]
  | d::l=> if 1<d.1.length then pack d.1 (f::g::d.2)::draw f g l else draw f g l

theorem drop_short (φ : Pol ι R →+* S) (h : ∀ f : Bool,φ (obs [f])=0)
    (w : Word) (hshort : ¬1<w.length) : φ (nonemptyTrace w)=0 := by
  cases w with
  | nil => simp [nonemptyTrace]
  | cons f w =>
    cases w with
    | nil => simp [nonemptyTrace,h]
    | cons g w => simp at hshort

theorem local_draw (φ : Pol ι R →+* S) (h : ∀ f : Bool,φ (obs [f])=0) (l : List Cut) :
    φ ((l.map fun d=>nonemptyTrace d.1*outSign d.2).sum) =
      bag φ (draw false true l)-bag φ (draw true false l) := by
  induction l with
  | nil => simp [draw,bag]
  | cons d l ih =>
    by_cases e : 1<d.1.length
    · have ne : d.1≠[] := by rintro z; simp [z] at e
      simp only [draw,e,ite_true,bag_cons,List.map_cons,List.sum_cons,map_add]
      rw [ih]
      simp only [map_mul,nonemptyTrace,if_neg ne,outSign,map_sub]
      ring
    · simp [draw,e,drop_short φ h d.1 e,ih]

def collect (f g a b : Bool) (w : Word) : List Diagram :=
  (cuts f w).flatMap fun c=>draw a b (cuts g (c.2++c.1))

theorem channel_draw (φ : Pol ι R →+* S) (h : ∀ f : Bool,φ (obs [f])=0) (f g : Bool) (w : Word) :
    φ (channel f g w nonemptyTrace) = bag φ (collect f g false true w)-bag φ (collect f g true false w) := by
  unfold channel collect
  generalize cuts f w=l
  induction l with
  | nil => simp [bag]
  | cons c l ih =>
    simp only [List.map_cons,List.sum_cons,map_add,local_draw φ h,List.flatMap_cons,bag_append,ih]
    ring

def pos (w : Word) := collect false true false true w ++ collect true false true false w
def neg (w : Word) := collect false true true false w ++ collect true false false true w

theorem actual_outputs (φ : Pol ι R →+* S) (h : ∀ f : Bool,φ (obs [f])=0) (w : Word) :
    φ (nonplanar w)=bag φ (pos w)-bag φ (neg w) := by
  simp [nonplanar,channel_draw φ h,pos,neg,bag_append];ring

theorem certify (φ : Pol ι R →+* S) (h : ∀ f : Bool,φ (obs [f])=0) (w : Word)
    (knownPlus knownMinus : List Diagram) (cert : (pos w++knownMinus).Perm (neg w++knownPlus)) :
    φ (nonplanar w)=bag φ knownPlus-bag φ knownMinus := by
  rw [actual_outputs φ h]
  have C := bag_eq_of_perm φ _ _ cert
  rw [bag_append,bag_append] at C
  linear_combination C

end AdS5CFT4.Perturbative.TraceCut
#print axioms AdS5CFT4.Perturbative.TraceCut.certify

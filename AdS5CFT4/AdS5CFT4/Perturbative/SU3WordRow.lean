import AdS5CFT4.Perturbative.SU3HolomorphicLink

/-! Evaluate the actual holomorphic nearest-neighbor row on
three-letter cyclic words. Open bonds recurse on the word;
the final seam is the explicit last-first exchange. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SU3Chain
abbrev Word:=List Flavor

def openRow : Word→(Word→ℂ)→ℂ
  | a::b::w,f=>f (a::b::w)-f (b::a::w)+openRow (b::w) (fun v=>f (a::v))
  | _,_=>0

def seam(w:Word):Word:=w.getLastD 0::w.tail.dropLast++[w.headD 0]

def closedRow(w:Word)(f:Word→ℂ):ℂ:=openRow w f+f w-f (seam w)

def zeros(n:ℕ):Word:=List.replicate n 0

theorem zeros_succ(n:ℕ):zeros (n+1)=0::zeros n:=by
  simp [zeros,List.replicate_succ]

theorem zeros_append(n m:ℕ):zeros (n+m)=zeros n++zeros m:=by
  simp only [zeros,List.replicate_add]

theorem zero_commute(n:ℕ)(w:Word):zeros n++(0::w)=0::(zeros n++w):=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [zeros_succ,List.cons_append,ih]

theorem row_prefix (n:ℕ)(w:Word)(f:Word→ℂ):
    openRow (zeros n++0::w) f=openRow (0::w) (fun v=>f (zeros n++v)):=by
  induction n generalizing f with
  | zero=>rfl
  | succ n ih=>
    rw [zeros_succ]
    simp only [List.cons_append]
    rw [zero_commute n w,openRow]
    simp only [sub_self,zero_add]
    rw [←zero_commute n w,ih]

theorem row_zeros(n:ℕ)(f:Word→ℂ):openRow (zeros n) f=0:=by
  cases n with
  | zero=>rfl
  | succ n=>
    rw [show zeros (n+1)=zeros n++[0] by
      rw [zeros_append];rfl]
    exact row_prefix n [] f

theorem seam_vacuum(w:Word):seam (0::w++[0])=0::w++[0]:=by
  change seam ((0::w)++[0]) = _
  simp [seam]
  rw [←List.cons_append,List.getLast?_append_cons]
  rfl

theorem closed_open_vacuum(w:Word)(f:Word→ℂ):
    closedRow (0::w++[0]) f=openRow (0::w++[0]) f:=by
  rw [closedRow,seam_vacuum]
  ring

def twoWord(l g r:ℕ)(a b:Flavor):Word:=
  zeros l++a::zeros g++b::zeros r

theorem twoWord_append_tail(l g r:ℕ)(a b:Flavor):
    twoWord l g (r+1) a b=twoWord l g r a b++[0]:=by
  unfold twoWord
  rw [zeros_append]
  simp [List.append_assoc,zeros]

theorem row_last_impurity (r:ℕ)(b:Flavor)(f:Word→ℂ):
    openRow (0::b::0::zeros r) f=
      2*f (0::b::0::zeros r)-f (b::0::0::zeros r)-f (0::0::b::zeros r):=by
  rw [openRow,openRow]
  have Z:openRow (0::zeros r) (fun v=>f (0::b::v))=0:=by
    rw [←zeros_succ,row_zeros]
  rw [Z]
  ring

/-- Two separated impurities, arbitrary vacuum gap and both
vacuum ends, true four nontrivial exchange bonds. -/
theorem row_separated_inner (g r:ℕ)(a b:Flavor)(f:Word→ℂ):
    openRow (0::a::zeros (g+1)++b::0::zeros r) f=
      4*f (0::a::zeros (g+1)++b::0::zeros r)
      -f (a::0::zeros (g+1)++b::0::zeros r)
      -f (0::0::a::zeros g++b::0::zeros r)
      -f (0::a::zeros g++b::0::0::zeros r)
      -f (0::a::zeros (g+2)++b::zeros r):=by
  rw [zeros_succ]
  simp only [List.cons_append]
  rw [openRow,openRow]
  have E:0::(zeros g++b::0::zeros r)=zeros g++0::b::0::zeros r:=(zero_commute g (b::0::zeros r)).symm
  rw [E,row_prefix,row_last_impurity]
  simp only [zeros_succ,List.cons_append,zero_commute]
  ring

/-- Contact: the middle nearest-neighbor bond exchanges the
two actual, potentially different scalar flavors. -/
theorem row_contact_inner (r:ℕ)(a b:Flavor)(f:Word→ℂ):
    openRow (0::a::b::0::zeros r) f=
      3*f (0::a::b::0::zeros r)
      -f (a::0::b::0::zeros r)
      -f (0::b::a::0::zeros r)
      -f (0::a::0::b::zeros r):=by
  rw [openRow,openRow,openRow]
  have Z:openRow (0::zeros r) (fun v=>f (0::a::b::v))=0:=by
    rw [←zeros_succ,row_zeros]
  rw [Z]
  ring

#print axioms row_separated_inner
#print axioms row_contact_inner
#print axioms closed_open_vacuum
end AdS5CFT4.Perturbative.SU3Chain

import AdS5CFT4.SUSY.SevenParityJoin

/-! # The actual missing even operator column at L=7

The two traces of V have lengths 5+2. We independently count
their cross joins and internal bonds. Singleton output terms
are removed ONLY after the traceless evaluation.
-/
namespace AdS5CFT4.SUSY.SevenParity
open AdS5CFT4.Perturbative Matrix TraceCut
noncomputable section
variable {ι R T:Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing T]

def wA : Word := [false,false,false,true,true]
def wB : Word := [false,false,true,false,true]
def wC : Word := [false,false,true,true,true]
def wF : Word := [false,true,false,true,true]
def wZZ : Word := [true,true]
def wXZ : Word := [false,true]
def a7 : Word := [false,false,false,true,true,true,true]
def b7 : Word := [false,false,true,true,true,false,true]
def c7 : Word := [false,false,true,false,true,true,true]
def d7 : Word := [false,false,true,true,false,true,true]
def e7 : Word := [false,true,false,true,false,true,true]

def even : Pol ι R := 2*obs a7-3*obs b7-3*obs c7+2*obs d7+2*obs e7
def odd : Pol ι R := obs b7-obs c7
def double : Pol ι R :=
  (obs wA-obs wB)*obs wZZ-(obs wC-obs wF)*obs wXZ

def selectedPos : List Word :=
  crossPos wA wZZ++crossNeg wB wZZ++crossNeg wC wXZ++crossPos wF wXZ
def selectedNeg : List Word :=
  crossNeg wA wZZ++crossPos wB wZZ++crossPos wC wXZ++crossNeg wF wXZ

lemma canonical_sum (l:List Word) :
    (((l.map canon).map obs).sum:Pol ι R)=(l.map obs).sum := by
  simp [List.map_map,Function.comp_def,canon,best_obs]

set_option maxRecDepth 32768 in
theorem join_certificate :
    ((selectedPos++List.replicate 12 b7++List.replicate 12 c7).map canon).Perm
      ((selectedNeg++List.replicate 8 a7++List.replicate 8 d7++List.replicate 8 e7).map canon) := by decide

theorem exact_join_read :
    (((selectedPos.map obs).sum- (selectedNeg.map obs).sum):Pol ι R)=4*even := by
  have H:=(join_certificate.map (obs:Word→Pol ι R)).sum_eq
  rw [canonical_sum,canonical_sum] at H
  simp only [List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,nsmul_eq_mul] at H
  unfold even
  linear_combination H

def live (g:Bool) : List Word → List Word
  | []=>[]
  | []::l=>live g l
  | (x::w)::l=>if x=g then w::live g l else live g l

def bondPos (w:Word):List Word :=
  (live true (roots false w)).map (fun s=>false::true::s)++
  (live false (roots true w)).map (fun s=>true::false::s)
def bondNeg (w:Word):List Word :=
  (live true (roots false w)).map (fun s=>true::false::s)++
  (live false (roots true w)).map (fun s=>false::true::s)

lemma live_read (g:Bool)(l:List Word) :
    ((l.map (nextBond g)).sum:Pol ι R)=((live g l).map outSign).sum := by
  induction l with
  | nil=>rfl
  | cons w l ih=>
    cases w with
    | nil=>simp [live,nextBond,ih]
    | cons x w=>by_cases h:x=g <;>simp [live,nextBond,h,ih]

lemma bond_read (f g:Bool)(w:Word) :
    (bonds f g w:Pol ι R)=((live g (roots f w)).map outSign).sum := by
  rw [←live_read]
  simp [bonds,roots,List.map_map,Function.comp_def]

lemma out_list_read (l:List Word) :
    ((l.map outSign).sum:Pol ι R)=
      ((l.map (fun s=>false::true::s)).map obs).sum-
      ((l.map (fun s=>true::false::s)).map obs).sum := by
  induction l with
  | nil=>simp
  | cons x l ih=>simp [outSign,ih];ring

theorem planar_read (w:Word) :
    (planarH w:Pol ι R)=((bondPos w).map obs).sum-((bondNeg w).map obs).sum := by
  unfold planarH bondPos bondNeg
  rw [bond_read,bond_read,out_list_read,out_list_read]
  simp only [List.map_append,List.sum_append]
  ring

lemma cert_planar (w u v:Word) (h : ((bondPos w++[v,v]).map canon).Perm
    ((bondNeg w++[u,u]).map canon)) : (planarH w:Pol ι R)=2*(obs u-obs v) := by
  have H:=(h.map (obs:Word→Pol ι R)).sum_eq
  rw [canonical_sum,canonical_sum] at H
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at H
  rw [planar_read]
  linear_combination H

lemma planA : (planarH wA:Pol ι R)=2*(obs wA-obs wB) := cert_planar _ _ _ (by decide)
lemma planB : (planarH wB:Pol ι R)=2*(obs wB-obs wA) := cert_planar _ _ _ (by decide)
lemma planC : (planarH wC:Pol ι R)=2*(obs wC-obs wF) := cert_planar _ _ _ (by decide)
lemma planF : (planarH wF:Pol ι R)=2*(obs wF-obs wC) := cert_planar _ _ _ (by decide)

lemma planZZ : (planarH wZZ:Pol ι R)=0 := by
  rw [planar_read]
  change (0:Pol ι R)-0=0
  simp
lemma planXZ : (planarH wXZ:Pol ι R)=0 := by
  rw [planar_read]
  have H : ((bondPos wXZ).map canon).Perm ((bondNeg wXZ).map canon) := by decide
  have E:=(H.map (obs:Word→Pol ι R)).sum_eq
  rw [canonical_sum,canonical_sum] at E
  exact sub_eq_zero.mpr E

lemma zero_np (φ:Pol ι R→+*T)(h:∀ f,φ (obs [f])=0)(w:Word)
    (cert : (pos w).Perm (neg w)) : φ (nonplanar w)=0 := by
  rw [actual_outputs φ h]
  exact sub_eq_zero.mpr (bag_eq_of_perm φ _ _ cert)

lemma factorA (φ:Pol ι R→+*T)(h:∀ f,φ (obs [f])=0):
    φ (oneLoop (obs wA))=(2*(Fintype.card ι:T))*(φ (obs wA)-φ (obs wB)):=by
  rw [planar_and_nonplanar,planA,map_add,map_mul,map_mul,map_sub,map_natCast,map_ofNat,
    zero_np φ h wA (by decide),add_zero];ring
lemma factorB (φ:Pol ι R→+*T)(h:∀ f,φ (obs [f])=0):
    φ (oneLoop (obs wB))=(2*(Fintype.card ι:T))*(φ (obs wB)-φ (obs wA)):=by
  rw [planar_and_nonplanar,planB,map_add,map_mul,map_mul,map_sub,map_natCast,map_ofNat,
    zero_np φ h wB (by decide),add_zero];ring
lemma factorC (φ:Pol ι R→+*T)(h:∀ f,φ (obs [f])=0):
    φ (oneLoop (obs wC))=(2*(Fintype.card ι:T))*(φ (obs wC)-φ (obs wF)):=by
  rw [planar_and_nonplanar,planC,map_add,map_mul,map_mul,map_sub,map_natCast,map_ofNat,
    zero_np φ h wC (by decide),add_zero];ring
lemma factorF (φ:Pol ι R→+*T)(h:∀ f,φ (obs [f])=0):
    φ (oneLoop (obs wF))=(2*(Fintype.card ι:T))*(φ (obs wF)-φ (obs wC)):=by
  rw [planar_and_nonplanar,planF,map_add,map_mul,map_mul,map_sub,map_natCast,map_ofNat,
    zero_np φ h wF (by decide),add_zero];ring
lemma factorZZ (φ:Pol ι R→+*T)(h:∀ f,φ (obs [f])=0):φ (oneLoop (obs wZZ))=0 := by
  rw [planar_and_nonplanar,planZZ,mul_zero,zero_add,zero_np φ h wZZ (by decide)]
lemma factorXZ (φ:Pol ι R→+*T)(h:∀ f,φ (obs [f])=0):φ (oneLoop (obs wXZ))=0 := by
  rw [planar_and_nonplanar,planXZ,mul_zero,zero_add,zero_np φ h wXZ (by decide)]

/-- Original one-loop double-trace action, with no BKS matrix input. -/
theorem actual_even_double (φ:Pol ι R→+*T)(h:∀ f,φ (obs [f])=0) :
    φ (oneLoop double)=4*φ even+4*(Fintype.card ι:T)*φ double := by
  unfold double at *
  simp only [sub_mul,oneLoop_sub,actual_join,map_add,map_sub,map_mul,map_natCast,map_ofNat,
    factorA φ h,factorB φ h,factorC φ h,factorF φ h,factorZZ φ h,factorXZ φ h]
  have H:=congrArg φ (exact_join_read (ι:=ι) (R:=R))
  simp only [selectedPos,selectedNeg,List.map_append,List.sum_append,map_add,map_sub,map_mul,map_ofNat] at H
  linear_combination H

#print axioms exact_join_read
#print axioms actual_even_double
end
end AdS5CFT4.SUSY.SevenParity

import AdS5CFT4.Perturbative.CorrelatorNullTripleLiveSum

/-! The independent ladder, tennis court and box×double-box denominator
products in position/dual-momentum coordinates of 1108.3557v3 Eq.3.14.
Each surviving original numerator cancels only the actual propagators
missing in that physical topology. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CorrelatorNullTriple
set_option backward.isDefEq.respectTransparency false

abbrev Dist:=Fin 7→Fin 7→ℂ

def boxDen(W:Dist)(a b c d i:Fin 7):ℂ:=W a i*W b i*W c i*W d i

def hDen(W:Dist)(a b c d j k:Fin 7):ℂ:=
  W a j*W c j*W d j*W b k*W c k*W d k*W j k

def Lden(W:Dist)(a b c d i j k:Fin 7):ℂ:=
  W a i*W c i*W d i*W c j*W d j*W b k*W c k*W d k*W i j*W j k

def Tden(W:Dist)(a b c d i j k:Fin 7):ℂ:=
  W a i*W c i*W a j*W d j*W b k*W c k*W d k*W i j*W i k*W j k

def commonDen(W:Dist)(a b c d i j k:Fin 7):ℂ:=
  boxDen W a b c d i*boxDen W a b c d j*boxDen W a b c d k*W i j*W i k*W j k

def Gphysical(W:Dist)(a b c d i j k:Fin 7):ℂ:=W a b*W c d^2/(boxDen W a b c d i*hDen W a b c d j k)

def Lphysical(W:Dist)(a b c d i j k:Fin 7):ℂ:=W c d^2/Lden W a b c d i j k

def Tphysical(W:Dist)(a b c d i j k:Fin 7):ℂ:=W c d*W a k/Tden W a b c d i j k

theorem Gcancel(W:Dist)(S:∀i j,W i j=W j i)(a b c d i j k:Fin 7)
    (N:commonDen W a b c d i j k≠0):
    evalEdges W (boxLadderEdges a b c d i j k)/commonDen W a b c d i j k=
    Gphysical W a b c d i j k:=by
  let C:=W b j*W a k*W i j*W i k
  have E:commonDen W a b c d i j k=(boxDen W a b c d i*hDen W a b c d j k)*C:=by
    unfold commonDen boxDen hDen C;ring
  have Z:C≠0:=fun h=>N (by rw [E,h,mul_zero])
  have P:(boxDen W a b c d i*hDen W a b c d j k)≠0:=fun h=>N (by rw [E,h,zero_mul])
  rw [E]
  unfold evalEdges boxLadderEdges Gphysical
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,sorted_eval W S]
  field_simp [Z,P] <;>unfold C <;>ring

theorem Lcancel(W:Dist)(S:∀i j,W i j=W j i)(a b c d i j k:Fin 7)
    (N:commonDen W a b c d i j k≠0):
    evalEdges W (ladderEdges a b c d i j k)/commonDen W a b c d i j k=
    Lphysical W a b c d i j k:=by
  let C:=W b i*W a j*W b j*W a k*W i k
  have E:commonDen W a b c d i j k=Lden W a b c d i j k*C:=by
    unfold commonDen boxDen Lden C;ring
  have Z:C≠0:=fun h=>N (by rw [E,h,mul_zero])
  have P:Lden W a b c d i j k≠0:=fun h=>N (by rw [E,h,zero_mul])
  rw [E]
  unfold evalEdges ladderEdges Lphysical
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,sorted_eval W S]
  field_simp [Z,P] <;>unfold C <;>ring

theorem Tcancel(W:Dist)(S:∀i j,W i j=W j i)(a b c d i j k:Fin 7)
    (N:commonDen W a b c d i j k≠0):
    evalEdges W (tennisEdges a b c d i j k)/commonDen W a b c d i j k=
    Tphysical W a b c d i j k:=by
  let C:=W a k*W b i*W d i*W b j*W c j
  have E:commonDen W a b c d i j k=Tden W a b c d i j k*C:=by
    unfold commonDen boxDen Tden C;ring
  have Z:C≠0:=fun h=>N (by rw [E,h,mul_zero])
  have P:Tden W a b c d i j k≠0:=fun h=>N (by rw [E,h,zero_mul])
  rw [E]
  unfold evalEdges tennisEdges Tphysical
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,sorted_eval W S]
  field_simp [Z,P] <;>unfold C <;>ring

def denominator(W:Dist):ℂ:=commonDen W 0 1 2 3 4 5 6

def frame(t:Fin 8):Fin 7×Fin 7×Fin 7×Fin 7:=
  ![(0,2,1,3),(0,2,1,3),(0,2,1,3),(2,0,1,3),
    (1,3,0,2),(1,3,0,2),(1,3,0,2),(3,1,0,2)] t

theorem box_frame(W:Dist)(t:Fin 8)(i:Fin 7):
    boxDen W (frame t).1 (frame t).2.1 (frame t).2.2.1 (frame t).2.2.2 i=
    boxDen W 0 1 2 3 i:=by
  fin_cases t <;>norm_num [frame,boxDen] <;> (try ring) <;> simp

theorem internal_perm(W:Dist)(S:∀i j,W i j=W j i)(p:Fin 6):
    commonDen W 0 1 2 3 (ins p).1 (ins p).2.1 (ins p).2.2=denominator W:=by
  fin_cases p <;>norm_num [ins,denominator,commonDen] <;>
    (try simp only [S 5 4,S 6 4,S 6 5]) <;>ring

theorem common_frame(W:Dist)(S:∀i j,W i j=W j i)(t:Fin 8)(p:Fin 6):
    commonDen W (frame t).1 (frame t).2.1 (frame t).2.2.1 (frame t).2.2.2
      (ins p).1 (ins p).2.1 (ins p).2.2=denominator W:=by
  unfold commonDen
  simp only [box_frame]
  exact internal_perm W S p

def sourcePhysical(W:Dist)(t:Fin 8)(p:Fin 6):ℂ:=
  let (a,b,c,d):=frame t
  let (i,j,k):=ins p
  match t with
  | 0 | 4 =>Gphysical W a b c d i j k
  | 1 | 5 =>Lphysical W a b c d i j k
  | _=>Tphysical W a b c d i j k

theorem actual_source_cancel(W:Dist)(S:∀i j,W i j=W j i)(N:denominator W≠0)
    (t:Fin 8)(p:Fin 6):
    evalEdges W (sourceEdges t p)/denominator W=sourcePhysical W t p:=by
  let i:Fin 7:=(ins p).1
  let j:Fin 7:=(ins p).2.1
  let k:Fin 7:=(ins p).2.2
  have Q:=common_frame W S t p
  rw [←Q] at N ⊢
  fin_cases t
  · change commonDen W 0 2 1 3 i j k≠0 at N
    change evalEdges W (boxLadderEdges 0 2 1 3 i j k)/commonDen W 0 2 1 3 i j k=Gphysical W 0 2 1 3 i j k
    exact Gcancel W S 0 2 1 3 i j k N
  · change commonDen W 0 2 1 3 i j k≠0 at N
    change evalEdges W (ladderEdges 0 2 1 3 i j k)/commonDen W 0 2 1 3 i j k=Lphysical W 0 2 1 3 i j k
    exact Lcancel W S 0 2 1 3 i j k N
  · change commonDen W 0 2 1 3 i j k≠0 at N
    change evalEdges W (tennisEdges 0 2 1 3 i j k)/commonDen W 0 2 1 3 i j k=Tphysical W 0 2 1 3 i j k
    exact Tcancel W S 0 2 1 3 i j k N
  · change commonDen W 2 0 1 3 i j k≠0 at N
    change evalEdges W (tennisEdges 2 0 1 3 i j k)/commonDen W 2 0 1 3 i j k=Tphysical W 2 0 1 3 i j k
    exact Tcancel W S 2 0 1 3 i j k N
  · change commonDen W 1 3 0 2 i j k≠0 at N
    change evalEdges W (boxLadderEdges 1 3 0 2 i j k)/commonDen W 1 3 0 2 i j k=Gphysical W 1 3 0 2 i j k
    exact Gcancel W S 1 3 0 2 i j k N
  · change commonDen W 1 3 0 2 i j k≠0 at N
    change evalEdges W (ladderEdges 1 3 0 2 i j k)/commonDen W 1 3 0 2 i j k=Lphysical W 1 3 0 2 i j k
    exact Lcancel W S 1 3 0 2 i j k N
  · change commonDen W 1 3 0 2 i j k≠0 at N
    change evalEdges W (tennisEdges 1 3 0 2 i j k)/commonDen W 1 3 0 2 i j k=Tphysical W 1 3 0 2 i j k
    exact Tcancel W S 1 3 0 2 i j k N
  · change commonDen W 3 1 0 2 i j k≠0 at N
    change evalEdges W (tennisEdges 3 1 0 2 i j k)/commonDen W 3 1 0 2 i j k=Tphysical W 3 1 0 2 i j k
    exact Tcancel W S 3 1 0 2 i j k N

#print axioms actual_source_cancel
end AdS5CFT4.Perturbative.CorrelatorNullTriple

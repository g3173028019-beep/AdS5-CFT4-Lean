import AdS5CFT4.Localization.BubbleFirstScreenStable

/-! Actual scalar reduction of the full complex ADHM moment map
for the one-dimensional first-screen chain, including both endpoints
and the m=0 two-framing node. This is also the linearization used
subsequently at each compensated fixed support. -/
open Finset Matrix
noncomputable section
namespace AdS5CFT4.Localization.BubbleFirstScreen

def prevEdge(d:Data)(i:ℕ):ℂ:=if i=0 then 0 else d.a (i-1)*d.b (i-1)
def nextEdge(m:ℕ)(d:Data)(i:ℕ):ℂ:=if i < m then d.a i*d.b i else 0
def moment(m:ℕ)(d:Data)(i:ℕ):ℂ:=
    prevEdge d i-nextEdge m d i+(if i=0 then d.ih*d.jh else 0)+(if i=m then d.il*d.jl else 0)

theorem AB_diag(m:ℕ)(d:Data):arrowsA m d*arrowsB m d=Matrix.diagonal (fun i:V m=>prevEdge d i):=by
  ext i j
  rw [Matrix.mul_apply,Matrix.diagonal_apply]
  by_cases H:i=j
  · subst j
    rw [if_pos rfl]
    by_cases I:i.val=0
    · rw [prevEdge,if_pos I]
      apply sum_eq_zero;intro l _
      simp [arrowsA,show i.val ≠ l.val+1 by omega]
    · let l:V m:=⟨i.val-1,by have:=i.isLt;omega⟩
      rw [sum_eq_single l]
      · have J:i.val=l.val+1:=by dsimp [l];omega
        simp only [arrowsA,arrowsB,prevEdge,if_neg I,if_pos J]
        rfl
      · intro u _ U
        have M:i.val ≠ u.val+1:=by
          intro E;apply U;apply Fin.val_injective;dsimp [l];omega
        simp [arrowsA,M]
      · simp
  · rw [if_neg H]
    apply sum_eq_zero;intro l _
    by_cases J:i.val=l.val+1
    · have E:j.val ≠ l.val+1:=by intro F;apply H;exact Fin.val_injective (J.trans F.symm)
      simp [arrowsB,E]
    · simp [arrowsA,J]

theorem BA_diag(m:ℕ)(d:Data):arrowsB m d*arrowsA m d=Matrix.diagonal (fun i:V m=>nextEdge m d i):=by
  ext i j
  rw [Matrix.mul_apply,Matrix.diagonal_apply]
  by_cases H:i=j
  · subst j
    rw [if_pos rfl]
    by_cases I:i.val < m
    · let l:V m:=⟨i.val+1,by omega⟩
      rw [sum_eq_single l]
      · simp [arrowsA,arrowsB,nextEdge,I,l,mul_comm]
      · intro u _ U
        have M:u.val ≠ i.val+1:=by intro E;apply U;apply Fin.val_injective;exact E
        simp [arrowsB,M]
      · simp
    · rw [nextEdge,if_neg I]
      apply sum_eq_zero;intro l _
      have E:l.val ≠ i.val+1:=by intro E;have:=l.isLt;omega
      simp [arrowsB,E]
  · rw [if_neg H]
    apply sum_eq_zero;intro l _
    by_cases J:l.val=i.val+1
    · have E:l.val ≠ j.val+1:=by intro F;apply H;apply Fin.val_injective;omega
      simp [arrowsA,E]
    · simp [arrowsB,J]

theorem IJ_diag(m:ℕ)(d:Data):
    frameI m d*frameJ m d=Matrix.diagonal (fun i:V m=>
      (if i.val=0 then d.ih*d.jh else 0)+(if i.val=m then d.il*d.jl else 0)):=by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply]
  by_cases H:i=j
  · subst j
    simp only [if_pos rfl,frameI,frameJ,endpoint,if_neg (by decide : (1:W) ≠ 0)]
    split_ifs <;> ring
  · have E0:i.val ≠ 0∨j.val ≠ 0:=by
      by_contra! H0;apply H;apply Fin.val_injective;omega
    have Em:i.val ≠ m∨j.val ≠ m:=by
      by_contra! Hm;apply H;apply Fin.val_injective;omega
    rcases E0 with A|A <;> rcases Em with B|B <;> simp [frameI,frameJ,endpoint,H,A,B]

theorem actual_moment(m:ℕ)(d:Data):
    arrowsA m d*arrowsB m d-arrowsB m d*arrowsA m d+frameI m d*frameJ m d=0  ↔ 
      ∀i  ≤  m,moment m d i=0:=by
  rw [AB_diag,BA_diag,IJ_diag]
  constructor
  · intro H i I
    let j:V m:=⟨i,by omega⟩
    have E:=congrFun (congrFun H j) j
    simpa [moment,j,Matrix.add_apply,Matrix.sub_apply,add_assoc] using E
  · intro H;ext i j
    by_cases D:i=j
    · subst j;simpa [moment,Matrix.add_apply,Matrix.sub_apply,add_assoc] using H i (by have:=i.isLt;omega)
    · simp [Matrix.add_apply,Matrix.sub_apply,D]

def add(d v:Data):Data:=⟨fun i=>d.a i+v.a i,fun i=>d.b i+v.b i,d.ih+v.ih,d.il+v.il,d.jh+v.jh,d.jl+v.jl⟩
def scale(s:ℂ)(v:Data):Data:=⟨fun i=>s*v.a i,fun i=>s*v.b i,s*v.ih,s*v.il,s*v.jh,s*v.jl⟩
def edgeJet(d v:Data)(i:ℕ):ℂ:=v.a i*d.b i+d.a i*v.b i
def jhJet(d v:Data):ℂ:=v.ih*d.jh+d.ih*v.jh
def jlJet(d v:Data):ℂ:=v.il*d.jl+d.il*v.jl
def linMoment(m:ℕ)(d v:Data)(i:ℕ):ℂ:=
    (if i=0 then 0 else edgeJet d v (i-1))-(if i < m then edgeJet d v i else 0)+
    (if i=0 then jhJet d v else 0)+(if i=m then jlJet d v else 0)

theorem actual_linearization(m:ℕ)(d v:Data)(ε:ℂ)(i:ℕ):
    moment m (add d (scale ε v)) i=moment m d i+ε*linMoment m d v i+ε^2*moment m v i:=by
  simp only [moment,prevEdge,nextEdge,linMoment,edgeJet,jhJet,jlJet,add,scale]
  split_ifs <;> ring

def tangent(m:ℕ)(d v:Data):Prop:=∀i ≤ m,linMoment m d v i=0

#print axioms actual_moment
#print axioms actual_linearization
end AdS5CFT4.Localization.BubbleFirstScreen
end

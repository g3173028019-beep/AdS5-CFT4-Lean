import AdS5CFT4.Perturbative.RNSCriticalMatterGhost

/-! Independently measure the local RNS matter supercurrent
G=i ψ·∂X in α'=2 normalization. The fermion and derivative
boson come from distinct free sectors; moving ψ past ∂X
carries +1. There is exactly one double cross-contraction
and two single cross-contractions; no assumed super-Virasoro
OPE enters their evaluation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.RNS
open Finset Complex

def Gweight(s:ℂ):ℂ:=I*s

def GGdouble(s z w:ℂ):ℂ:=Gweight s^2*fermionContr s 0 0 z w*bosonContr s z w

theorem measured_GG_double(s z w:ℂ)(hs:s^2=1):
    GGdouble s z w=pole 3 z w:=by
  unfold GGdouble Gweight bosonContr fermionContr differentiatedPole derivativeFactor
  norm_num
  have H:s^4=1:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,hs,one_pow]
  rw [←pole_product 1 2]
  calc
    _= -(I^2)*s^4*(pole 1 z w*pole 2 z w):=by ring
    _=_:=by rw [I_sq,H];ring

/-- r=1 or 2, from the actual ψψ and ∂X∂X contractions.
Taylor coefficient of the remaining normal-ordered bilinear
is read on respective arbitrary scalar jets B,P. -/
def GGsingle(s:ℂ)(r:ℕ)(B P:ℕ→ℕ→ℂ):ℂ:=
  Gweight s^2*((if r≤1 then s*B (1-r) 0/((1-r).factorial:ℂ) else 0)+
    (if r≤2 then -s*P (2-r) 0/((2-r).factorial:ℂ) else 0))

theorem measured_GG_single(s:ℂ)(hs:s^2=1)(B P:ℕ→ℕ→ℂ)
    (hP:∀i j,P i j=-P j i):
    GGsingle s 2 B P=0 ∧ GGsingle s 1 B P=2*(bosonT s B+fermionT s P):=by
  have H:P 0 0=0:=by linear_combination (1/2:ℂ)*hP 0 0
  have E:=hP 1 0
  norm_num [GGsingle,Gweight,bosonT,fermionT,matterWeight,H,E]
  calc
    _=I^2*s^2*s*(B 0 0+P 0 1):=by ring
    _=_:=by rw [I_sq,hs];ring

def colorGGDouble {d:ℕ}(i j:Fin d)(z w:ℂ):ℂ:=
  Gweight (targetSign i)*Gweight (targetSign j)*colorFermion i j 0 0 z w*
    colorBoson i j z w

theorem measured_color_GG {d:ℕ}(i j:Fin d)(z w:ℂ):
    colorGGDouble i j z w=if i=j then pole 3 z w else 0:=by
  by_cases H:i=j
  · subst j
    have A:colorGGDouble i i z w=GGdouble (targetSign i) z w:=by
      simp [colorGGDouble,GGdouble,colorFermion,colorBoson,pow_two]
    rw [A,measured_GG_double _ _ _ (target_sign_sq i)]
    simp
  · simp [colorGGDouble,colorFermion,colorBoson,H]

def matterGG {d:ℕ}(z w:ℂ)(B P:Fin d→ℕ→ℕ→ℂ):ℂ:=
  (∑i:Fin d,∑j:Fin d,colorGGDouble i j z w)+
    ∑i:Fin d, (GGsingle (targetSign i) 2 (B i) (P i)*pole 2 z w+
      GGsingle (targetSign i) 1 (B i) (P i)*pole 1 z w)

theorem actual_matter_GG {d:ℕ}(z w:ℂ)(B P:Fin d→ℕ→ℕ→ℂ)
    (hP:∀i a b,P i a b=-P i b a):
    matterGG z w B P=(d:ℂ)*pole 3 z w+2*matterStress B P*pole 1 z w:=by
  have H(i:Fin d):=measured_GG_single (targetSign i) (target_sign_sq i) (B i) (P i) (hP i)
  unfold matterGG matterStress
  simp_rw [measured_color_GG,(H _).1,(H _).2]
  simp [Finset.sum_ite_eq,Finset.mul_sum,Finset.sum_mul]

theorem ten_dimensional_GG(z w:ℂ)(B P:Fin 10→ℕ→ℕ→ℂ)
    (hP:∀i a b,P i a b=-P i b a):
    matterGG z w B P=10*pole 3 z w+2*matterStress B P*pole 1 z w:=by
  rw [actual_matter_GG z w B P hP]
  norm_num

#print axioms measured_GG_double
#print axioms measured_GG_single
#print axioms actual_matter_GG
end AdS5CFT4.Perturbative.RNS

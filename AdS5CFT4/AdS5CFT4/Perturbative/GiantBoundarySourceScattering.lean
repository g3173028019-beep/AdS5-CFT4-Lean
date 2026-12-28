import AdS5CFT4.Perturbative.GiantBoundaryTensorRE

/-! Actual scalar impurity scattering matrix of hep-th/0501078v2
Eqs.3.30–3.39, including the conjugate flavor channels (where
eliminating the bound ̅Y amplitude is source input). The original
complex phase variables x=e^(ik1), y=e^(ik2) are kept until the
factorization is proved. A fixed flavor sign is essential for the
crossed conjugate channel. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantBoundary
open Complex

def opposite(a:Flavor):Flavor:=(1-a.1,1-a.2)
def flavorSign(a:Flavor):ℂ:=if a=(0,1) then -1 else 1
def gaugeSign(f:PairWave):PairWave:=fun a b=>flavorSign a*flavorSign b*f a b

theorem gauge_square(f:PairWave):gaugeSign (gaugeSign f)=f:=by
  funext a b
  unfold gaugeSign flavorSign
  split <;> split <;> ring

def den(x y:ℂ):ℂ:=1+y*(x-2)
def Pnum(x y:ℂ):ℂ:=x-y
def Inum(x y:ℂ):ℂ:= -(x-1)*(y-1)
def sourceU(x y:ℂ):ℂ:=Pnum x y/den x y
def sourceAlpha(x y:ℂ):ℂ:= -(x-1)^2*(y-1)^2/(den x y*den y x)
def sourceBeta(x y:ℂ):ℂ:= -(x-y)^2/(den x y*den y x)
def sourceGamma(x y:ℂ):ℂ:= -(x-1)*(x-y)*(y-1)/(den x y*den y x)

theorem num_sum(x y:ℂ):Inum x y+Pnum x y= -den y x:=by unfold Inum Pnum den;ring
theorem num_D(x y:ℂ):Inum x y=Pnum x y-den x y:=by unfold Inum Pnum den;ring

def factorSource(x y:ℂ)(f:PairWave):PairWave:=fun a b=>
  gaugeSign (tensorR (Inum x y) (Pnum x y) (gaugeSign f)) a b/(-(den x y*den y x))

theorem raw_conjugate(a:Flavor)(h d:ℂ)(f:PairWave):
    gaugeSign (tensorR h d (gaugeSign f)) a (opposite a)=
      h^2*f a (opposite a)+d^2*f (opposite a) a-
        h*d*(f ((opposite a).1,a.2) (a.1,(opposite a).2)+
          f (a.1,(opposite a).2) ((opposite a).1,a.2)):=by
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [gaugeSign,tensorR,rL,rR,opposite,flavorSign] <;> ring

theorem raw_nonconjugate(a b:Flavor)(N:b≠opposite a)(h d:ℂ)(f:PairWave):
    gaugeSign (tensorR h d (gaugeSign f)) a b=
      (h+d)*(h*f a b+d*f b a):=by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [opposite] at N <;>
    simp [gaugeSign,tensorR,rL,rR,flavorSign] <;> ring

theorem literal_conjugate(x y:ℂ)(D:den x y≠0)(E:den y x≠0)(a:Flavor)(f:PairWave):
    factorSource x y f a (opposite a)=
      sourceAlpha x y*f a (opposite a)+sourceBeta x y*f (opposite a) a+
        sourceGamma x y*(f ((opposite a).1,a.2) (a.1,(opposite a).2)+
          f (a.1,(opposite a).2) ((opposite a).1,a.2)):=by
  unfold factorSource
  rw [raw_conjugate]
  unfold Inum Pnum sourceAlpha sourceBeta sourceGamma
  field_simp [D,E]
  ring

theorem literal_nonconjugate(x y:ℂ)(D:den x y≠0)(E:den y x≠0)(a b:Flavor)
    (N:b≠opposite a)(f:PairWave):
    factorSource x y f a b=(sourceU x y-1)*f a b+sourceU x y*f b a:=by
  unfold factorSource
  rw [raw_nonconjugate _ _ N,num_sum,num_D]
  unfold sourceU
  field_simp [D,E]

#print axioms literal_conjugate
#print axioms literal_nonconjugate
end AdS5CFT4.Perturbative.GiantBoundary

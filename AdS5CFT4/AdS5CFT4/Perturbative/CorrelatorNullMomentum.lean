import AdS5CFT4.Perturbative.CorrelatorNullInsertion

/-! The independent color-ordered four-gluon MHV box uses actual
momentum differences. Primary physical input: 1007.3246v3
Eqs.(5.11)–(5.12), with identical loop-measure convention; upstream
MHVTwoParticleBox verifies the independent selected state-summed
unitarity-cut numerator in its stripped-i convention. Do not assume
the momentum-space box propagators equal chosen dual factors.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.CorrelatorNull
open FourMass Finset

def p(x:X)(i:Fin 4):V ℂ:=x i-x (i+1)
def k(x:X)(y:V ℂ):V ℂ:=x 0-y

theorem conservation(x:X):(∑i:Fin 4,p x i)=0:=by
  funext j
  simp [Fin.sum_univ_four,p,Pi.sub_apply]
  ring

theorem external_null(x:X)(N:nullEdge x):∀i,FourMass.sq (p x i)=0:=by
  obtain ⟨A,B,C,D⟩:=N
  intro i
  fin_cases i
  · exact A
  · exact B
  · exact C
  · exact D

theorem s_momentum(x:X):FourMass.sq (p x 0+p x 1)=sInv x:=by
  have E:p x 0+p x 1=x 0-x 2:=by
    funext j
    change (x 0 j-x 1 j)+(x 1 j-x 2 j)=x 0 j-x 2 j;ring
  rw [E];rfl

theorem t_momentum(x:X):FourMass.sq (p x 1+p x 2)=tInv x:=by
  have E:p x 1+p x 2=x 1-x 3:=by
    funext j
    change (x 1 j-x 2 j)+(x 2 j-x 3 j)=x 1 j-x 3 j;ring
  rw [E];rfl

def momentumDen(x:X)(y:V ℂ):ℂ:=
    FourMass.sq (k x y)*FourMass.sq (k x y-p x 0)*FourMass.sq (k x y-p x 0-p x 1)*FourMass.sq (k x y+p x 3)

theorem actual_momentum_den(x:X)(y:V ℂ):momentumDen x y=spokes x y:=by
  have P:k x y-p x 0=x 1-y:=by
    funext j
    change x 0 j-y j-(x 0 j-x 1 j)=x 1 j-y j;ring
  have Q:k x y-p x 0-p x 1=x 2-y:=by
    rw [P]
    funext j
    change x 1 j-y j-(x 1 j-x 2 j)=x 2 j-y j;ring
  have R:k x y+p x 3=x 3-y:=by
    funext j
    change x 0 j-y j+(x 3 j-x 0 j)=x 3 j-y j;ring
  rw [momentumDen,Q,P,R];rfl

/-- The normalized tree amplitude is 1.
Select its actual one-loop scalar-box coefficient in the same
normalization as the insertion measure κ₁, not a new coefficient
fitted to the correlator. -/
def amplitude1(x:X)(y:V ℂ)(κ₁:ℂ):ℂ:=
    FourMass.sq (p x 0+p x 1)*FourMass.sq (p x 1+p x 2)*(κ₁/momentumDen x y)

theorem first_amplitude_coefficient(x:X)(y:V ℂ)(κ₁:ℂ):
    amplitude1 x y κ₁=sInv x*tInv x*loopBox x y κ₁:=by
  rw [amplitude1,s_momentum,t_momentum,actual_momentum_den,loopBox]

theorem null_square_integrand(h:Harm)(x:X)(y:V ℂ)(κ₁:ℂ)
    (N:nullEdge x)(H:HP h≠0):
    canceledRatio h x y κ₁=2*amplitude1 x y κ₁:=by
  rw [first_amplitude_coefficient,null_inserted_ratio h x y κ₁ N H]
  ring

#print axioms actual_momentum_den
#print axioms null_square_integrand
end AdS5CFT4.Perturbative.CorrelatorNull

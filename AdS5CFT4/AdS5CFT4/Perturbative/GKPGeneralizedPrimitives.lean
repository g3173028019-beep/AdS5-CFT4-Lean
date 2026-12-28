import AdS5CFT4.Perturbative.GKPGeneralizedDensity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! Exact elementary antiderivatives of ordinary and mixed
frequencies, with genuine derivative proof on nonnegative
momentum. The mixed primitive uses x=p+sqrt(p²+a²). -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Generalized
open Real

def massRoot(m x:ℝ):ℝ:=√(x^2+m)

theorem massRoot_pos(m x:ℝ)(M:0<m):0<massRoot m x:=sqrt_pos.mpr (by positivity)
theorem massRoot_sq(m x:ℝ)(M:0<m):(massRoot m x)^2=x^2+m:=sq_sqrt (by positivity)

theorem massRoot_jet(m x:ℝ)(M:0<m):
    HasDerivAt (massRoot m) (x/massRoot m x) x:=by
  have A:=((hasDerivAt_id x).pow 2).add_const m
  convert A.sqrt (by positivity:x^2+m≠0) using 1
  · rfl
  · unfold massRoot
    simp
    ring

theorem rootLog_jet(m x:ℝ)(M:0<m)(X:0≤x):
    HasDerivAt (fun x=>log (x+massRoot m x)) (1/massRoot m x) x:=by
  have A:0<massRoot m x:=massRoot_pos m x M
  have B:0<x+massRoot m x:=add_pos_of_nonneg_of_pos X A
  have H:=((hasDerivAt_id x).add (massRoot_jet m x M)).log B.ne'
  convert H using 1
  · rfl
  · simp only [Pi.add_apply,id_eq]
    field_simp [A.ne',B.ne']
    ring

def ordinaryPrim(m x:ℝ):ℝ:=(x*massRoot m x+m*log (x+massRoot m x))/2

theorem ordinaryPrim_jet(m x:ℝ)(M:0<m)(X:0≤x):
    HasDerivAt (ordinaryPrim m) (massRoot m x) x:=by
  have A:=massRoot_pos m x M
  have H:=(((hasDerivAt_id x).mul (massRoot_jet m x M)).add
    ((rootLog_jet m x M X).const_mul m)).div_const 2
  convert H using 1
  · rfl
  · simp only [id_eq]
    field_simp [A.ne']
    nlinarith only [massRoot_sq m x M]

def mixedPrimX(a b x:ℝ):ℝ:=
  x*massRoot b x/4-a/2*(massRoot b x/x)+(b/4+a/2)*log (x+massRoot b x)

theorem mixedPrimX_jet(a b x:ℝ)(B:0<b)(X:0<x):
    HasDerivAt (mixedPrimX a b) (massRoot b x/2*(1+a/x^2)) x:=by
  have M:=massRoot_pos b x B
  have D:=massRoot_jet b x B
  have H:=((((hasDerivAt_id x).mul D).div_const 4).sub
    ((D.div (hasDerivAt_id x) X.ne').const_mul (a/2))).add
    ((rootLog_jet b x B X.le).const_mul (b/4+a/2))
  convert H using 1
  · rfl
  · simp only [id_eq]
    field_simp [M.ne',X.ne']
    have Q:=massRoot_sq b x B
    linear_combination (norm:=ring) (2*x^2)*Q

def massA(u:ℝ):ℝ:=4-4*u^2
def massB(u:ℝ):ℝ:=4*u^2
def mixedX(u p:ℝ):ℝ:=p+rad u p
def mixedPrim(u p:ℝ):ℝ:=mixedPrimX (massA u) (massB u) (mixedX u p)

theorem mixedX_pos(u p:ℝ)(P:0≤p)(U:u^2<1):0<mixedX u p:=by
  unfold mixedX rad
  exact add_pos_of_nonneg_of_pos P (sqrt_pos.mpr (by nlinarith [sq_nonneg p]))

theorem rad_mass_eq(u p:ℝ):rad u p=massRoot (massA u) p:=by
  unfold rad massRoot massA
  congr 1
  ring

theorem mixedX_jet(u p:ℝ)(U:u^2<1):
    HasDerivAt (mixedX u) (1+p/rad u p) p:=by
  have A:0<massA u:=by unfold massA;linarith
  have H:HasDerivAt (rad u) (p/rad u p) p:=by
    rw [show rad u = massRoot (massA u) by funext p;exact rad_mass_eq u p]
    exact massRoot_jet _ _ A
  exact (hasDerivAt_id p).add H

theorem mixedX_identity(u p:ℝ)(U:u^2≤1):
    mixedX u p^2+massA u=2*mixedX u p*rad u p:=by
  unfold mixedX massA
  nlinarith only [rad_sq u p U]

theorem mixedPrim_jet(u p:ℝ)(P:0≤p)(U:0<u)(V:u<1):
    HasDerivAt (mixedPrim u) (mixedFreq u p) p:=by
  have V2:u^2<1:=by nlinarith
  have A:0<massA u:=by unfold massA;linarith
  have B:0<massB u:=by unfold massB;positivity
  have X:=mixedX_pos u p P V2
  have R:0<rad u p:=by rw [rad_mass_eq];exact massRoot_pos _ _ A
  have D:=mixedPrimX_jet (massA u) (massB u) (mixedX u p) B X
  have H:=D.comp p (mixedX_jet u p V2)
  convert H using 1
  · rfl
  · rw [mixed_shape _ _ P V2.le]
    have E:massRoot (massB u) (mixedX u p)=mixedShape u p:=by
      unfold massRoot massB mixedX mixedShape rad
      congr 1;ring
    rw [←E]
    have F:1+p/rad u p=mixedX u p/rad u p:=by unfold mixedX;field_simp [R.ne'];ring
    rw [F]
    have I:1+massA u/(mixedX u p)^2=2*rad u p/mixedX u p:=by
      field_simp [X.ne']
      nlinarith only [mixedX_identity u p V2.le]
    rw [I]
    field_simp [R.ne',X.ne'] <;> ring

#print axioms ordinaryPrim_jet
#print axioms mixedPrim_jet
end AdS5CFT4.Perturbative.GKP.Generalized

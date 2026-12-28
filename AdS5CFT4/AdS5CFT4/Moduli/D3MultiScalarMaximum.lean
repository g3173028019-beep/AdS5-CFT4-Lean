import AdS5CFT4.Moduli.D3MultiScalarGeometry
import Mathlib.Analysis.Calculus.DerivativeTest
/-! Weak maximum argument for genuine Cartesian scalar jets.
At a local maximum every second directional derivative is
nonpositive, proved using the real one-dimensional derivative
test and the actual shifted jets. This avoids assuming a
multidimensional maximum principle or treating totalized
derivatives as genuine differentiability. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.StaticScalar
open Real Set Filter Finset
open scoped Topology BigOperators

abbrev Grad:=D3Transverse→Fin 6→ℝ
abbrev Hess:=D3Transverse→Fin 6→Fin 6→ℝ

structure Jets (Ω:Set D3Transverse)(f:D3Transverse→ℝ)(d:Grad)(dd:Hess):Prop where
  first : ∀y∈Ω,∀i,HasDerivAt (fun t:ℝ=>f (y+t•transverseAxis i)) (d y i) 0
  second : ∀y∈Ω,∀i j,HasDerivAt (fun t:ℝ=>d (y+t•transverseAxis j) i) (dd y i j) 0

def lap(dd:Hess)(y:D3Transverse):ℝ:=∑i:Fin 6,dd y i i

theorem Jets.add {Ω:Set D3Transverse}{f₁ f₂:D3Transverse→ℝ}{d₁ d₂:Grad}{D₁ D₂:Hess}
    (A:Jets Ω f₁ d₁ D₁)(B:Jets Ω f₂ d₂ D₂):
    Jets Ω (fun y=>f₁ y+f₂ y) (fun y i=>d₁ y i+d₂ y i) (fun y i j=>D₁ y i j+D₂ y i j):=by
  constructor
  · intro y hy i;exact (A.first y hy i).add (B.first y hy i)
  · intro y hy i j;exact (A.second y hy i j).add (B.second y hy i j)

theorem Jets.scale {Ω:Set D3Transverse}{f:D3Transverse→ℝ}{d:Grad}{D:Hess}
    (A:Jets Ω f d D)(c:ℝ):
    Jets Ω (fun y=>c*f y) (fun y i=>c*d y i) (fun y i j=>c*D y i j):=by
  constructor
  · intro y hy i;exact (A.first y hy i).const_mul c
  · intro y hy i j;exact (A.second y hy i j).const_mul c

theorem Jets.const (Ω:Set D3Transverse)(c:ℝ):Jets Ω (fun _=>c) (fun _ _=>0) (fun _ _ _=>0):=by
  constructor
  · intro y hy i;exact hasDerivAt_const 0 c
  · intro y hy i j;exact hasDerivAt_const 0 0

theorem slice_shift {Ω:Set D3Transverse}{f:D3Transverse→ℝ}{d:Grad}{D:Hess}
    (A:Jets Ω f d D)(y:D3Transverse)(i:Fin 6)(t:ℝ)(ht:y+t•transverseAxis i∈Ω):
    HasDerivAt (fun s:ℝ=>f (y+s•transverseAxis i)) (d (y+t•transverseAxis i) i) t:=by
  have J:HasDerivAt (fun s:ℝ=>f ((y+t•transverseAxis i)+s•transverseAxis i))
      (d (y+t•transverseAxis i) i) (t-t):=by rw [sub_self];exact A.first _ ht i
  have K:=J.comp_sub_const t t
  convert K using 1
  funext s
  congr 1
  rw [sub_smul];abel

theorem second_slice {Ω:Set D3Transverse}(O:IsOpen Ω){f:D3Transverse→ℝ}{d:Grad}{D:Hess}
    (A:Jets Ω f d D){y:D3Transverse}(hy:y∈Ω)(i:Fin 6):
    HasDerivAt (deriv (fun t:ℝ=>f (y+t•transverseAxis i))) (D y i i) 0:=by
  have C:Continuous (fun t:ℝ=>y+t•transverseAxis i):=by fun_prop
  have N:∀ᶠ t in 𝓝 (0:ℝ),y+t•transverseAxis i∈Ω:=
    C.continuousAt.preimage_mem_nhds (O.mem_nhds (by simpa using hy))
  have E:∀ᶠ t in 𝓝 (0:ℝ),deriv (fun t:ℝ=>f (y+t•transverseAxis i)) t=d (y+t•transverseAxis i) i:=by
    filter_upwards [N] with t ht
    exact (slice_shift A y i t ht).deriv
  exact (A.second y hy i i).congr_of_eventuallyEq E

theorem max_second_nonpositive {f:ℝ→ℝ}(h:IsLocalMax f 0)
    (d:ℝ)(J:HasDerivAt f d 0)(D:ℝ)(K:HasDerivAt (deriv f) D 0):D≤0:=by
  by_contra! hn
  have jd:d=0:=h.hasDerivAt_eq_zero J
  have min:IsLocalMin f 0:=isLocalMin_of_deriv_deriv_pos (by rw [K.deriv];exact hn)
    (J.deriv.trans jd) J.continuousAt
  have E:f=ᶠ[𝓝 (0:ℝ)](fun _=>f 0):=by
    filter_upwards [h,min] with t H L
    exact le_antisymm H L
  have Z:deriv (deriv f) (0:ℝ)=0:=by simpa using E.deriv.deriv_eq
  rw [K.deriv] at Z
  linarith

theorem local_maximum_trace_nonpositive {Ω:Set D3Transverse}(O:IsOpen Ω)
    {f:D3Transverse→ℝ}{d:Grad}{D:Hess}(A:Jets Ω f d D)
    {y:D3Transverse}(hy:y∈Ω)(hm:IsLocalMax f y):
    lap D y≤0:=by
  unfold lap
  apply sum_nonpos
  intro i _
  let F:=fun t:ℝ=>f (y+t•transverseAxis i)
  have C:Continuous (fun t:ℝ=>y+t•transverseAxis i):=by fun_prop
  have M:IsLocalMax F 0:=by
    change ∀ᶠ t in 𝓝 (0:ℝ),F t≤F 0
    have N:=C.continuousAt (x:=0)
    have T:∀ᶠ t in 𝓝 (0:ℝ),f (y+t•transverseAxis i)≤f y:=by
      have M':∀ᶠ w in 𝓝 (y+(0:ℝ)•transverseAxis i),f w≤f y:=by
        change (∀ᶠ w in 𝓝 y,f w≤f y) at hm
        simpa using hm
      exact N.tendsto.eventually M'
    simpa [F] using T
  exact max_second_nonpositive M _ (A.first y hy i) _ (second_slice O A hy i)

#print axioms slice_shift
#print axioms second_slice
#print axioms max_second_nonpositive
#print axioms local_maximum_trace_nonpositive
end AdS5CFT4.Moduli.Multi.StaticScalar

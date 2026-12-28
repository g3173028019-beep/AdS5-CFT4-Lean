import AdS5CFT4.Moduli.LocalizedTTStaticGeometry
/-! True mixed static S³-invariant tensor perturbation and its exact
trace/divergence in the verified Euclidean Schwarzschild–AdS metric.
The algebraic elimination of the time component has an apparent pole
at r²=2m (the stationary optical potential). A regular original TT
tensor must obey the compatibility condition there; one may not simply
divide by the vanishing factor in a global GL shooting problem. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized.GL
open Localized Localized.Ix Real
open scoped BigOperators

def component(A B C:ℝ)(i:Idx):ℝ:=match i with
  | v=>A
  | r=>B
  | a _=>C
def mixedTensor(A B C:ℝ)(i j:Idx):ℝ:=if i=j then component A B C i else 0
def mixedField(A B C:ℝ→ℝ)(u:ℝ)(i j:Idx):ℝ:=mixedTensor (A u) (B u) (C u) i j

def mixedCov(F A B C:ℝ→ℝ)(u:ℝ)(k i j:Idx):ℝ:=
  partialR k (fun t=>mixedField A B C t i j) u+
    sumIx (fun p=>diagConnection F u i k p*mixedField A B C u p j-
      diagConnection F u p k j*mixedField A B C u i p)
def mixedTrace(A B C:ℝ):ℝ:=sumIx (fun i=>mixedTensor A B C i i)
def mixedDiv(F A B C:ℝ→ℝ)(u:ℝ)(j:Idx):ℝ:=sumIx (fun i=>mixedCov F A B C u i i j)

theorem mixedField_jet {A B C:ℝ→ℝ}{u a' b' c':ℝ}
    (dA:HasDerivAt A a' u)(dB:HasDerivAt B b' u)(dC:HasDerivAt C c' u)(i j:Idx):
    HasDerivAt (fun t=>mixedField A B C t i j) (mixedTensor a' b' c' i j) u:=by
  by_cases h:i=j
  · subst j
    cases i<;>simpa [mixedField,mixedTensor,component] using (show _ from by first | exact dA | exact dB | exact dC)
  · simp [mixedField,mixedTensor,h]
    exact hasDerivAt_const _ _

theorem literal_trace(A B C:ℝ):mixedTrace A B C=A+B+3*C:=by
  simp [mixedTrace,sumIx,mixedTensor,component,Finset.sum_const]

theorem mixedCov_components {F A B C:ℝ→ℝ}{u f' a' b' c':ℝ}
    (up:0<u)(fp:0<F u)(dF:HasDerivAt F f' u)
    (dA:HasDerivAt A a' u)(dB:HasDerivAt B b' u)(dC:HasDerivAt C c' u)(k i j:Idx):
    mixedCov F A B C u k i j=
      (if k=r then mixedTensor a' b' c' i j else 0)+
      diagSymbols u (F u) f' i k j*(component (A u) (B u) (C u) j-
        component (A u) (B u) (C u) i):=by
  unfold mixedCov partialR
  simp only [(mixedField_jet dA dB dC _ _).deriv,diag_actual_connection up fp dF]
  congr 1
  cases k<;>cases i<;>cases j<;>simp [sumIx,mixedField,mixedTensor,component,diagSymbols,
      δ,ite_mul,mul_ite,ite_div,div_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
  all_goals try split_ifs
  all_goals try simp_all
  all_goals ring

def radialTT(f f' u A B C B':ℝ):ℝ:=
  B'+f'/(2*f)*(B-A)+3/u*(B-C)
theorem literal_divergence {F A B C:ℝ→ℝ}{u f' a' b' c':ℝ}
    (up:0<u)(fp:0<F u)(dF:HasDerivAt F f' u)
    (dA:HasDerivAt A a' u)(dB:HasDerivAt B b' u)(dC:HasDerivAt C c' u)(j:Idx):
    mixedDiv F A B C u j=
      if j=r then radialTT (F u) f' u (A u) (B u) (C u) b' else 0:=by
  unfold mixedDiv
  simp only [mixedCov_components up fp dF dA dB dC]
  cases j<;>simp [sumIx,diagSymbols,mixedTensor,component,radialTT,δ,Finset.sum_const]
  all_goals ring

theorem exact_TT {F A B C:ℝ→ℝ}{u f' a' b' c':ℝ}
    (up:0<u)(fp:0<F u)(dF:HasDerivAt F f' u)
    (dA:HasDerivAt A a' u)(dB:HasDerivAt B b' u)(dC:HasDerivAt C c' u):
    (mixedTrace (A u) (B u) (C u)=0∧∀j,mixedDiv F A B C u j=0)↔
      A u+B u+3*C u=0∧radialTT (F u) f' u (A u) (B u) (C u) b'=0:=by
  rw [literal_trace]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,by simpa [literal_divergence up fp dF dA dB dC] using h r⟩
  · rintro ⟨t,h⟩
    exact ⟨t,fun j=>by rw [literal_divergence up fp dF dA dB dC];split_ifs <;>simp_all⟩

def eliminationDenom(f f' u:ℝ):ℝ:=u*f'-2*f
def eliminationNumer(f f' u B B':ℝ):ℝ:=2*u*f*B'+(u*f'+8*f)*B
theorem actual_TT_elimination {f f' u A B C B':ℝ}(up:0<u)(fp:0<f)
    (tr:A+B+3*C=0):
    radialTT f f' u A B C B'=0↔eliminationDenom f f' u*A=eliminationNumer f f' u B B':=by
  have e:2*u*f*radialTT f f' u A B C B'=
      eliminationNumer f f' u B B'-eliminationDenom f f' u*A:=by
    unfold radialTT eliminationNumer eliminationDenom
    field_simp [up.ne',fp.ne']
    linear_combination -2*f*tr
  constructor
  · intro h;rw [h,mul_zero] at e;linarith
  · intro h;rw [h,sub_self] at e
    exact (mul_eq_zero.mp e).resolve_left (by positivity)

theorem TT_time_component {f f' u A B C B':ℝ}(up:0<u)(fp:0<f)
    (tr:A+B+3*C=0)(div:radialTT f f' u A B C B'=0)
    (dn:eliminationDenom f f' u≠0):
    A=eliminationNumer f f' u B B'/eliminationDenom f f' u:=by
  apply (eq_div_iff dn).mpr
  rw [mul_comm]
  exact (actual_TT_elimination up fp tr).mp div

theorem TT_pole_compatibility {f f' u A B C B':ℝ}(up:0<u)(fp:0<f)
    (tr:A+B+3*C=0)(div:radialTT f f' u A B C B'=0)
    (dn:eliminationDenom f f' u=0):
    u*B'+5*B=0:=by
  have e: u*f'=2*f:=by unfold eliminationDenom at dn;linarith
  have h:eliminationNumer f f' u B B'=0:=by
    have z:=(actual_TT_elimination up fp tr).mp div
    rw [dn,zero_mul] at z;exact z.symm
  unfold eliminationNumer at h
  rw [e] at h
  have z:2*f*(u*B'+5*B)=0:=by linarith only [h]
  exact (mul_eq_zero.mp z).resolve_left (by positivity)

theorem uniform_denom {L m u:ℝ}(lp:0<L)(up:0<u):
    eliminationDenom (Global.F L m u) (Global.FD L m u) u = -2+4*m/u^2:=by
  unfold eliminationDenom Global.F Global.FD
  field_simp [lp.ne',up.ne'];ring

def opticalPotential(L m u:ℝ):ℝ:=Global.F L m u/u^2
theorem optical_jet {L m u:ℝ}(up:0<u):
    HasDerivAt (opticalPotential L m) (eliminationDenom (Global.F L m u) (Global.FD L m u) u/u^3) u:=by
  apply ((Global.dF L m up).div (hasDerivAt_pow 2 u) (pow_ne_zero _ up.ne')).congr_deriv
  unfold eliminationDenom
  field_simp [up.ne'];ring

def eliminationRadius(L H:ℝ):ℝ:=sqrt (2*Global.mass L H)
theorem eliminationRadius_exterior {L H:ℝ}(lp:0<L)(hp:0<H):H<eliminationRadius L H:=by
  have p:0<2*Global.mass L H:=by unfold Global.mass;positivity
  have s:=sq_sqrt p.le
  have hp':0<eliminationRadius L H:=sqrt_pos.mpr p
  unfold eliminationRadius at hp' ⊢
  have e:H^2<2*Global.mass L H:=by unfold Global.mass; nlinarith [show 0≤H^2*(H^2/L^2) by positivity]
  nlinarith

theorem uniform_pole_iff {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u):
    eliminationDenom (Global.F L (Global.mass L H) u)
      (Global.FD L (Global.mass L H) u) u=0↔u=eliminationRadius L H:=by
  rw [uniform_denom lp (hp.trans hu)]
  have p:0<2*Global.mass L H:=by unfold Global.mass;positivity
  have s:(eliminationRadius L H)^2=2*Global.mass L H:=sq_sqrt p.le
  have q:0<eliminationRadius L H:=sqrt_pos.mpr p
  constructor
  · intro h
    have e:u^2=2*Global.mass L H:=by field_simp [(hp.trans hu).ne'] at h;nlinarith
    nlinarith
  · rintro rfl
    rw [s]
    have n:Global.mass L H≠0:=by positivity [show 0<Global.mass L H by unfold Global.mass;positivity]
    field_simp [n];ring

#print axioms exact_TT
#print axioms actual_TT_elimination
#print axioms TT_pole_compatibility
#print axioms optical_jet
#print axioms uniform_pole_iff
end AdS5CFT4.Moduli.Localized.GL

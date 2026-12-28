import AdS5CFT4.Gauge.RindlerEnergySymplectic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
/-! True four-dimensional spatial Stokes integral, at fixed boost time
on a finite exterior box. Dirichlet vanishing of the real scalar on all
faces is sufficient to remove the symplectic work term. Actual field
gradients enter the KG Hamiltonian; no model of quantum entropy here. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler.Energy
open Real Set MeasureTheory AdS5CFT4.Gauge.Rindler
abbrev Slice:=Spatial→ℝ
def event(t:ℝ)(x:Slice):World:=Fin.cons t x
def e(i:Spatial):Slice:=Pi.single i 1
def push(x:Slice)(i:Spatial)(s:ℝ):Slice:=x+s • e i

theorem event_time(t:ℝ)(x:Slice):event t x 0=t:=rfl
theorem event_space(t:ℝ)(x:Slice)(i:Spatial):event t x i.succ=x i:=rfl
theorem event_diff (t:ℝ)(x:Slice):DifferentiableAt ℝ (event t) x:=by
  apply differentiableAt_pi.mpr
  intro j
  cases j using Fin.cases with
  | zero => exact differentiableAt_const t
  | succ i => exact differentiableAt_apply i x

theorem push0(x:Slice)(i:Spatial):push x i 0=x:=by simp [push]
theorem push_jet(x:Slice)(i:Spatial):HasDerivAt (push x i) (e i) 0:=by
  unfold push
  simpa using (hasDerivAt_const (0:ℝ) x).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const (e i))
theorem true_slice_shift(t:ℝ)(x:Slice)(i:Spatial)(s:ℝ):
    event t (push x i s)=shift (event t x) i.succ s:=by
  ext j
  cases j using Fin.cases with
  | zero => simp [event,push,shift,basis,Pi.single_apply]
  | succ j =>
    by_cases h:j=i
    · subst j;simp [event,push,shift,basis,e,Pi.single_apply]
    · simp [event,push,shift,basis,e,Pi.single_apply,h]

theorem actual_slice_partial {G:World→ℝ}{t:ℝ}{x:Slice}(H:DifferentiableAt ℝ G (event t x))(i:Spatial):
    fderiv ℝ (fun x=>G (event t x)) x (e i)=p G (event t x) i.succ:=by
  have Q:=H.comp x (event_diff t x)
  have A:=Q.hasFDerivAt.comp_hasDerivAt_of_eq 0 (push_jet x i) (push0 x i).symm
  have B:=actual_partial H i.succ
  have E:HasDerivAt (fun s=>G (event t (push x i s))) (p G (event t x) i.succ) 0:=by
    simpa only [true_slice_shift] using B
  exact A.unique E

def energyCharge(L M2 t:ℝ)(F:World→ℝ)(a b:Slice):ℝ:=
  ∫ x in Icc a b,energyAt L M2 F (event t x)
def symCharge(L t:ℝ)(F:World→ℝ)(a b:Slice):ℝ:=
  ∫ x in Icc a b,originalSym L F (event t x)

def faceTerm(L t:ℝ)(F:World→ℝ)(a b:Slice):ℝ:=
  ∑i:Spatial,((∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),
    workFlux L F i (event t (i.insertNth (b i) x)))-
    ∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),workFlux L F i (event t (i.insertNth (a i) x)))

theorem actual_spatial_stokes {L M2 t:ℝ}{a b:Slice}(lp:0<L)(rp:L<a 0)(box:a≤b)(F:World→ℝ)
    (H:∀x∈Icc a b,SmoothAt F (event t x))
    (P:∀x∈Icc a b,rawWave L M2 F (event t x)=0)
    (IE:IntegrableOn (fun x=>energyAt L M2 F (event t x)) (Icc a b))
    (IS:IntegrableOn (fun x=>originalSym L F (event t x)) (Icc a b)):
    faceTerm L t F a b=2*energyCharge L M2 t F a b-symCharge L t F a b:=by
  let V:=fun (i:Spatial)(x:Slice)=>workFlux L F i (event t x)
  let D:=fun (i:Spatial)(x:Slice)=>fderiv ℝ (V i) x
  have R (x:Slice)(hx:x∈Icc a b):L<event t x 1:=rp.trans_le (hx.1 0)
  have dif (x:Slice)(hx:x∈Icc a b)(i:Spatial):DifferentiableAt ℝ (V i) x:=
    (work_differentiable lp (R x hx) F (H x hx) i).comp x (event_diff t x)
  have loc (x:Slice)(hx:x∈Icc a b):(∑i:Spatial,D i x (e i))=
      2*energyAt L M2 F (event t x)-originalSym L F (event t x):=by
    have eq (i:Spatial):D i x (e i)=p (workFlux L F i) (event t x) i.succ:=
      actual_slice_partial (work_differentiable lp (R x hx) F (H x hx) i) i
    simp_rw [eq]
    exact on_shell_local_symplectic lp (R x hx) F (H x hx) (P x hx)
  have cont (i:Spatial):ContinuousOn (V i) (Icc a b):=fun x hx=>(dif x hx i).continuousAt.continuousWithinAt
  have J:IntegrableOn (fun x=>2*energyAt L M2 F (event t x)-originalSym L F (event t x)) (Icc a b):=
    (IE.const_mul 2).sub IS
  have integ:IntegrableOn (fun x=>∑i:Spatial,D i x (e i)) (Icc a b):=
    J.congr_fun (fun x hx=>(loc x hx).symm) measurableSet_Icc
  have theoremBox:=integral_divergence_of_hasFDerivAt_off_countable' (n:=3) a b box V D ∅ countable_empty cont
      (fun x hx i=>(dif x ⟨fun j=>(hx.1 j trivial).1.le,fun j=>(hx.1 j trivial).2.le⟩ i).hasFDerivAt) integ
  change (∫x in Icc a b,∑i:Spatial,D i x (e i))=faceTerm L t F a b at theoremBox
  rw [setIntegral_congr_fun measurableSet_Icc loc,integral_sub (IE.const_mul 2) IS,
    integral_const_mul] at theoremBox
  exact theoremBox.symm

def DirichletFaces(t:ℝ)(F:World→ℝ)(a b:Slice):Prop:=
  ∀i:Spatial,∀x∈Icc (i.removeNth a) (i.removeNth b),
    F (event t (i.insertNth (a i) x))=0 ∧ F (event t (i.insertNth (b i) x))=0

theorem zero_face {L t:ℝ}{F:World→ℝ}{a b:Slice}(zero:DirichletFaces t F a b):
    faceTerm L t F a b=0:=by
  unfold faceTerm
  apply Finset.sum_eq_zero
  intro i _
  have A:(∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),workFlux L F i (event t (i.insertNth (a i) x)))=0:=by
    rw [show (∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),workFlux L F i (event t (i.insertNth (a i) x)))=
      ∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),(0:ℝ) from
      setIntegral_congr_fun measurableSet_Icc (fun x hx=>by simp [workFlux,(zero i x hx).1])]
    simp
  have B:(∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),workFlux L F i (event t (i.insertNth (b i) x)))=0:=by
    rw [show (∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),workFlux L F i (event t (i.insertNth (b i) x)))=
      ∫x:Fin 3→ℝ in Icc (i.removeNth a) (i.removeNth b),(0:ℝ) from
      setIntegral_congr_fun measurableSet_Icc (fun x hx=>by simp [workFlux,(zero i x hx).2])]
    simp
  rw [A,B,sub_self]

theorem symplectic_twice_charge {L M2 t:ℝ}{a b:Slice}(lp:0<L)(rp:L<a 0)(box:a≤b)(F:World→ℝ)
    (H:∀x∈Icc a b,SmoothAt F (event t x))
    (P:∀x∈Icc a b,rawWave L M2 F (event t x)=0)
    (IE:IntegrableOn (fun x=>energyAt L M2 F (event t x)) (Icc a b))
    (IS:IntegrableOn (fun x=>originalSym L F (event t x)) (Icc a b))(zero:DirichletFaces t F a b):
    symCharge L t F a b=2*energyCharge L M2 t F a b:=by
  have T:=actual_spatial_stokes lp rp box F H P IE IS
  rw [zero_face zero] at T
  linarith

theorem nonnegative_charge {L M2 t:ℝ}{a b:Slice}(lp:0<L)(rp:L<a 0)(mp:0≤M2)(F:World→ℝ):
    0≤energyCharge L M2 t F a b:=by
  unfold energyCharge
  apply setIntegral_nonneg measurableSet_Icc
  intro x hx
  exact classical_energy_nonneg lp (rp.trans_le (hx.1 0)) mp _ _

#print axioms actual_spatial_stokes
#print axioms symplectic_twice_charge
#print axioms nonnegative_charge
end AdS5CFT4.Gauge.Rindler.Energy

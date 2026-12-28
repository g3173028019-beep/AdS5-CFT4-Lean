import AdS5CFT4.Moduli.STUStateInverse
import AdS5CFT4.Moduli.STUStabilityCriterion
/-! Three independent STU equilibrium state variables within the actual
positive horizon. Use s and j_i reduced by the common density
1/(16πG₅L³), with physical densities S=4πs, Q_i=2j_i/L,
E=3M/L² in this common unit. The temperature and chemical potentials
are derived from the previously checked actual STU geometry.
This EOS is a local-equilibrium classical large-N input for later flow. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real AdS5CFT4.Moduli.STU
def stuFactor (s:ℝ) (j:Charge):ℝ:=
  s^2/(s^2+j 0^2)+s^2/(s^2+j 1^2)+s^2/(s^2+j 2^2)-1
def stuEnergy (L s:ℝ) (j:Charge):ℝ:=3*energy0 s j/L^2
def stuTemp (L s:ℝ) (j:Charge):ℝ:=energy0 s j*stuFactor s j/(2*Real.pi*L^2*s)
def stuChem (L s:ℝ) (j:Charge) (i:Fin 3):ℝ:=energy0 s j*j i/(L*(s^2+j i^2))
def stuEntropy (s:ℝ):ℝ:=4*Real.pi*s
def stuCharge (L:ℝ) (j:Charge) (i:Fin 3):ℝ:=2*j i/L
theorem stu_actual_state {L s:ℝ} (lp:0<L) (sp:0<s) (j:Charge) (jp:∀i,0≤j i):
    stateEnergy (backQ s j) L (backH s j)=stuEnergy L s j ∧
    Temp (backQ s j) L (backH s j)=stuTemp L s j ∧
    stateEntropy (backQ s j) (backH s j)=stuEntropy s ∧
    ∀i:Fin 3,stateCharge (backQ s j) L (backH s j) i=stuCharge L j i ∧
        chem (backQ s j) L (backH s j) i=stuChem L s j i:=by
  obtain ⟨A,B,C⟩:=actual_back sp j jp
  have mp:=energy_pos s j
  have p(i:Fin 3):0<s^2+j i^2:=by positivity
  refine ⟨?_,?_,?_,?_⟩
  · unfold stateEnergy stuEnergy;rw [A]
  · unfold Temp stuTemp
    rw [A,B,backP sp]
    unfold c w
    rw [backB,backB,backB]
    unfold stuFactor
    field_simp [mp.ne',sp.ne',lp.ne',Real.pi_ne_zero,(p 0).ne',(p 1).ne',(p 2).ne'] <;>ring
  · unfold stateEntropy stuEntropy;rw [B]
  · intro i
    constructor
    · unfold stateCharge stuCharge;rw [C i]
    · unfold chem stuChem;rw [C i,backB]
      field_simp [mp.ne',lp.ne',(p i).ne'] <;>ring
theorem stu_euler {L s:ℝ} (lp:0<L) (sp:0<s) (j:Charge):
    stuTemp L s j*stuEntropy s+∑i:Fin 3,stuChem L s j i*stuCharge L j i=
      4*stuEnergy L s j/3:=by
  have p(i:Fin 3):0<s^2+j i^2:=by positivity
  unfold stuTemp stuEntropy stuChem stuCharge stuEnergy stuFactor
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rw [show (Fin.succ (0:Fin 2):Fin 3)=1 by rfl,show (Fin.succ (Fin.succ (0:Fin 1)):Fin 3)=2 by rfl]
  field_simp [lp.ne',sp.ne',Real.pi_ne_zero,(p 0).ne',(p 1).ne',(p 2).ne'] <;>ring
theorem stu_positive_low {L s:ℝ} (lp:0<L) (sp:0<s) (j:Charge) (jp:∀i,0≤j i) (js:∀i,j i<s):
    0<stuTemp L s j:=by
  have A(i:Fin 3):1/2<s^2/(s^2+j i^2):=by
    apply (lt_div_iff₀ (show 0<s^2+j i^2 by positivity)).mpr
    have H: j i^2<s^2:=(sq_lt_sq₀ (jp i) sp.le).mpr (js i)
    linarith
  have V:0<stuFactor s j:=by unfold stuFactor;linarith [A 0,A 1,A 2]
  unfold stuTemp;positivity [energy_pos s j,Real.pi_pos]
theorem stu_stable_low {L s:ℝ} (lp:0<L) (sp:0<s) (j:Charge) (jp:∀i,0≤j i) (js:∀i,j i<s):
    0<Temp (backQ s j) L (backH s j) ∧
    (∀α:ℝ,∀y:Charge,0<α^2+posY y→
      0<deriv (deriv (fun t=>energy0 (s*sf α t)
        (fun i=>s*cf (j i/s) (drift α (fun k=>j k/s) y i) t))) 0) ∧
    ∀r:ℝ,backH s j<r→0<D (backQ s j) (horizonM (backQ s j) (backH s j)) r:=by
  have tp:0<Temp (backQ s j) L (backH s j):=(stu_actual_state lp sp j jp).2.1.symm ▸ stu_positive_low lp sp j jp js
  refine ⟨tp,?_,fun r hr=>positiveTemp_outer (backH_pos sp j) lp (backQ_nonneg s j) tp hr⟩
  let x:Charge:=fun i=>j i/s
  change ∀α:ℝ,∀y:Charge,0<α^2+posY y→
      0<deriv (deriv (fun t=>energy0 (s*sf α t) (fun i=>s*cf (x i) (drift α x y i) t))) 0
  apply (actual_energy_PD_criterion sp x).mpr
  have p(i:Fin 3):0≤x i:=div_nonneg (jp i) sp.le
  have l(i:Fin 3):x i<1:=(div_lt_one sp).mpr (js i)
  have q(i:Fin 3):x i^2<1:=by
    have H: x i^2<(1:ℝ)^2:=(sq_lt_sq₀ (p i) zero_le_one).mpr (l i)
    simpa only [one_pow] using H
  refine ⟨by linarith [q 0],by linarith [q 0,q 1],?_⟩
  unfold detPolynomial
  have h1:0<1-x 0^2:=sub_pos.mpr (q 0)
  have h2:0<1-x 1^2:=sub_pos.mpr (q 1)
  have h3:0<1-x 2^2:=sub_pos.mpr (q 2)
  have V: 2-x 0^2-x 1^2-x 2^2+x 0^2*x 1^2*x 2^2 =
    (1-x 0^2)*(1-x 1^2)+(1-x 2^2)*(1-x 0^2*x 1^2):=by ring
  rw [V]
  have W:x 0^2*x 1^2<1:=by
    calc x 0^2*x 1^2 ≤ 1*x 1^2:=mul_le_mul_of_nonneg_right (q 0).le (sq_nonneg _)
         _ < 1:=by simpa using q 1
  exact add_pos (mul_pos h1 h2) (mul_pos h3 (sub_pos.mpr W))
#print axioms stu_actual_state
#print axioms stu_euler
#print axioms stu_stable_low
end AdS5CFT4.Gauge.Bjorken

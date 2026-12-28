import AdS5CFT4.Gauge.RenyiDisplacementUV
/-! Ordinary neutral twist-defect displacement normalization in
d=4. Physical inputs are arXiv:1607.07418 equations (1.5),
(3.12), (3.13), (3.14): replicated consistent Ward prescription
and subtraction of n=1 state, with identical local anomalous
terms. They imply the normalized C_D and proposed proportional
h_n result below. The gravitational β_n was independently
computed from the selected actual second-order radial solution.
The known second-order mismatch is reproduced, not a novel
counterexample or an all-n nonperturbative construction. -/
noncomputable section
namespace AdS5CFT4.Gauge.RenyiDisplacement
open Real

def twistWeight(A n s:ℝ):ℝ:=π*n*A*(s-s^2)
def cd(A n s β β1:ℝ):ℝ:=32*n*(2*A*(β-β1)+twistWeight A n s/(2*π*n))
def conjecture(A n s:ℝ):ℝ:=24/π*twistWeight A n s
def ct(A:ℝ):ℝ:=40*A/π^2
def cdRatio(e:ℝ):ℝ:=
  (4*π^2/5)*(1+e)*(2*(betaN e+1/8)+(replicaS e-(replicaS e)^2)/2)
def conjRatio(e:ℝ):ℝ:=
  (3*π^2/5)*(1+e)*(replicaS e-(replicaS e)^2)

theorem actual_readout {A e:ℝ}(hA:0<A)(he:0<1+e):
    cd A (1+e) (replicaS e) (betaN e) (-1/8)/ct A=cdRatio e ∧
    conjecture A (1+e) (replicaS e)/ct A=conjRatio e:=by
  unfold cd ct conjecture twistWeight cdRatio conjRatio
  constructor <;>field_simp [hA.ne',he.ne',pi_ne_zero] <;>ring

lemma massTaylor:Jet2 (fun e=>replicaS e-(replicaS e)^2) 0 (2/3) (-35/27):=by
  convert actual_s_jet.sub actual_s_jet.sq using 1 <;>norm_num
theorem true_CD_jet:Jet2 cdRatio 0 (2*π^2/5) (-11*π^2/30):=by
  have B:=(actual_beta_n_jet.add (Jet2.constant (1/8))).smul 2
  have M:=massTaylor.smul (1/2)
  have N:=sTaylor
  have J:=(N.mul (B.add M)).smul (4*π^2/5)
  convert J using 1 <;>try ring
  funext e;unfold cdRatio;ring
theorem conjectured_CD_jet:Jet2 conjRatio 0 (2*π^2/5) (-17*π^2/45):=by
  have J:=(sTaylor.mul massTaylor).smul (3*π^2/5)
  convert J using 1 <;>try ring
  funext e;unfold conjRatio;ring
theorem actual_known_mismatch:
    Jet2 (fun e=>cdRatio e-conjRatio e) 0 0 (π^2/90):=by
  convert true_CD_jet.sub conjectured_CD_jet using 1 <;>ring
theorem nonzero_second_difference:
    deriv (deriv (fun e=>cdRatio e-conjRatio e)) 0=π^2/45 ∧ 0<π^2/45:=by
  constructor
  · rw [actual_known_mismatch.second.deriv]
    ring
  · positivity [pi_pos]

#print axioms true_CD_jet
#print axioms actual_known_mismatch
#print axioms nonzero_second_difference
end AdS5CFT4.Gauge.RenyiDisplacement

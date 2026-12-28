import AdS5CFT4.Gauge.STUSumRuleKinetic
/-! The actual original STU X_i^{-2} Maxwell coupling and physical
Euclidean metric in the independently derived FG chart. Unlike the
stress spectral sum, the first nontrivial source weight is order z².
Both radial and temporal terms receive precisely the same coefficient.
No analytic completion of the finite-density BVP is assumed here. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrent
open Real AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.STUSumRule AdS5CFT4.Gauge.RenyiDisplacement

def a2 (Q:Charge)(i:Fin 3):ℝ:=2*(Q i-S1 Q/3)
def W (Q:Charge)(M u:ℝ)(i:Fin 3):ℝ:=
  (1+Q i*STUSumRule.Z (alpha Q) (beta Q M) u)^2/(h Q (alpha Q) (beta Q M) u)^(2/3:ℝ)
def Wr (Q:Charge)(M u:ℝ)(i:Fin 3):ℝ:=W Q M u i*radiusWeight Q M u/Uspace Q M u
def Wt (Q:Charge)(M u:ℝ)(i:Fin 3):ℝ:=W Q M u i*clockWeight Q M u/Uspace Q M u

theorem original_scalar {Q:Charge}{M ζ:ℝ}(zp:0<ζ)(sp:0<S (alpha Q) (beta Q M) (ζ^2))
    (qp:∀i,0≤Q i)(i:Fin 3):
    exp (-2*lX Q i (ζ*S (alpha Q) (beta Q M) (ζ^2))⁻¹)=W Q M (ζ^2) i :=by
  let z:=ζ*S (alpha Q) (beta Q M) (ζ^2)
  have p:0<z:=mul_pos zp sp
  have H:=actual_Harm_pos p qp
  have B0:B Q z⁻¹ i=(1+Q i*z^2)/z^2:=by
    unfold B;field_simp [p.ne'] <;>ring
  have H0:0<1+Q i*z^2:=by positivity [qp i]
  have E:z^2=STUSumRule.Z (alpha Q) (beta Q M) (ζ^2):=by unfold z STUSumRule.Z;ring
  change exp (-2*lX Q i z⁻¹)=_
  unfold lX
  rw [actual_Harm_P p,B0,log_div H.ne' (pow_ne_zero _ p.ne'),
      log_div H0.ne' (pow_ne_zero _ p.ne'),log_pow,log_pow]
  rw [show -2*((log (Harm Q (z^2))-(6:ℕ)*log z)/3 -
       (log (1+Q i*z^2)-(2:ℕ)*log z)) =
       2*log (1+Q i*z^2)-log (Harm Q (z^2))*(2/3) by norm_num;ring,
       exp_sub,← Real.rpow_def_of_pos H,
       show 2*log (1+Q i*z^2)=log ((1+Q i*z^2)^2) by rw [log_pow];norm_num,
       exp_log (pow_pos H0 2),E]
  rfl

theorem scalar_jet (Q:Charge)(M:ℝ)(i:Fin 3):
    ∃b:ℝ, Jet2 (fun u=>W Q M u i) 1 (a2 Q i) b:=by
  let a:=alpha Q
  let b:=beta Q M
  have X:=Z_jet a b
  have J:Jet2 (fun u=>1+Q i*STUSumRule.Z a b u) 1 (Q i) (2*a*Q i):=by
    convert (Jet2.constant 1).add (X.smul (Q i)) using 1 <;>ring
  have J2:Jet2 (fun u=>(1+Q i*STUSumRule.Z a b u)^2) 1 (2*Q i) (Q i^2+4*a*Q i):=by
    convert J.sq using 1 <;>ring
  have Y:=J2.unitDivide ((h_jet Q a b).unitPower (2/3))
  refine ⟨Q i^2+4*a*Q i-(2*Q i)*(2/3*S1 Q)+(2/3*S1 Q)^2-
    ((2/3)*(2*a*S1 Q+S2 Q)+(2/3)*(2/3-1)*(S1 Q)^2/2),?_⟩
  unfold W a2
  convert Y using 1 <;>norm_num [a,alpha] <;>ring

theorem actual_weight_jets (Q:Charge)(M:ℝ)(i:Fin 3):
    ∃r t:ℝ, Jet2 (fun u=>Wr Q M u i) 1 (a2 Q i) r ∧
       Jet2 (fun u=>Wt Q M u i) 1 (a2 Q i) t:=by
  obtain ⟨b,B⟩:=scalar_jet Q M i
  have X:Jet2 (Uspace Q M) 1 0 (b4 Q M):=actual_FG_space Q M
  have r:Jet2 (fun u=>W Q M u i*radiusWeight Q M u) 1 (a2 Q i) (b+radial4 Q M):=by
    convert B.mul (actual_radial_weight Q M) using 1 <;>ring
  have t:Jet2 (fun u=>W Q M u i*clockWeight Q M u) 1 (a2 Q i) (b+clock4 Q M):=by
    convert B.mul (actual_clock_weight Q M) using 1 <;>ring
  refine ⟨b+radial4 Q M-b4 Q M,b+clock4 Q M-b4 Q M,?_,?_⟩
  · unfold Wr;convert r.unitDivide X using 1 <;>ring
  · unfold Wt;convert t.unitDivide X using 1 <;>ring

/-- The original five-dimensional metric inverse and determinant,
including g^{xx}; the exact STU scalar multiplies these Maxwell
kinetic densities. -/
theorem true_metric_weight {Q:Charge}{M ζ:ℝ}(zp:0<ζ)
    (T:0<Utime Q M (ζ^2))(R:0<Urad Q M (ζ^2))(X:0<Uspace Q M (ζ^2))
    (sp:0<S (alpha Q) (beta Q M) (ζ^2))(qp:∀i,0≤Q i)(i:Fin 3):
    let r:=(ζ*S (alpha Q) (beta Q M) (ζ^2))⁻¹
    let g:=Matrix.diagonal (diagMetric Q M ζ)
    let gi:=Matrix.diagonal (fun i=>(diagMetric Q M ζ i)⁻¹)
    exp (-2*lX Q i r)*sqrt g.det*gi 1 1*gi 2 2=Wr Q M (ζ^2) i/ζ ∧
    exp (-2*lX Q i r)*sqrt g.det*gi 0 0*gi 2 2=Wt Q M (ζ^2) i/ζ :=by
  dsimp only
  have E:=actual_kinetic zp T R X
  dsimp only at E
  have x:Matrix.diagonal (fun i=>(diagMetric Q M ζ i)⁻¹) 2 2 =
    ζ^2/Uspace Q M (ζ^2):=by simp [diagMetric,div_eq_mul_inv] <;>ring
  rw [original_scalar zp sp qp i]
  constructor
  · rw [mul_assoc (W Q M (ζ^2) i) (sqrt _ ) _,E.1,x];unfold Wr;field_simp [zp.ne',X.ne'] <;>ring
  · rw [mul_assoc (W Q M (ζ^2) i) (sqrt _ ) _,E.2,x];unfold Wt;field_simp [zp.ne',X.ne'] <;>ring

theorem charge_sum (Q:Charge): ∑ i:Fin 3,a2 Q i=0 :=by
  unfold a2 S1
  norm_num [Fin.sum_univ_three]
  ring

#print axioms original_scalar
#print axioms actual_weight_jets
#print axioms true_metric_weight
end AdS5CFT4.Gauge.STURCurrent

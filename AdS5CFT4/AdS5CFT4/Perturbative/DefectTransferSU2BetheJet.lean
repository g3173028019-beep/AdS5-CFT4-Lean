import AdS5CFT4.Perturbative.SL2KonishiOneLoopJoint

/-! The correct *SU(2)* L=4 Bethe–Yang source at first order in x=g²,
not the SL(2) two-body S-matrix. The two-body SU(2) rational factor
has no explicit x correction in rapidity, dressing starts higher.
Reuse only actual shifted Zhukovsky momentum derivative and rational
angle differential measured in the other sector. The moving on-shell
first-order model and paired Gaudin ratio of Eq.(13,15) are derived.
No arbitrary-g short-chain or wrapping claim. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectTransfer
open Real SL2TreeHexagon

def su2Counts(x:ℝ)(z:ℝ×ℝ):ℝ×ℝ :=
  (4*weakP x z.1-deltaTree z,4*weakP x z.2+deltaTree z)

theorem actual_cyclic_count(x u:ℝ):
    (su2Counts x (u,-u)).1=weakCount x u:=by
  unfold su2Counts deltaTree weakCount weakP weakPair pTree
  rw [show u- -u=2*u by ring]
  ring

theorem su2_stationary:
    HasDerivAt (fun x=> (su2Counts x (uPath x,-uPath x)).1) 0 0:=by
  convert count_stationary using 1
  funext x
  exact actual_cyclic_count x (uPath x)

def sPath(x:ℝ):ℝ := (uPath x)^2

theorem sPath_zero:sPath 0=1/12:=by simp [sPath,uPath,u0sq]

theorem sPath_jet : HasDerivAt sPath (4/3) 0 :=by
  have H:=u_tangent.pow 2
  convert H using 1
  · rfl
  · simp only [u0,uPath,mul_zero,add_zero,pow_succ,pow_zero,one_mul]
    nlinarith [Real.sq_sqrt (by norm_num:0≤(3:ℝ))]

def pairPlus(x u:ℝ):ℝ:=4*pSlope x u
def pairMinus(x u:ℝ):ℝ:=4*pSlope x u-tau u

theorem actual_pair_gaudin(x u:ℝ)(U:u≠0):
    (fderiv ℝ (su2Counts x) (u,-u) (1,1)).1=pairPlus x u ∧
    (fderiv ℝ (su2Counts x) (u,-u) (1,-1)).1=pairMinus x u:=by
  let z:ℝ×ℝ:=(u,-u)
  let a:=pSlope x u
  let b:ℝ:= -2/(1+(u- -u)^2)
  have A0:=(weakP_u_deriv x u U).hasFDerivAt.comp z ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=z))
  have B0:=(weakP_u_deriv x (-u) (neg_ne_zero.mpr U)).hasFDerivAt.comp z ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=z))
  rw [pSlope_even] at B0
  have A:HasFDerivAt (fun t:ℝ×ℝ=>weakP x t.1) (a • ContinuousLinearMap.fst ℝ ℝ ℝ) z:=by
    convert A0 using 1
    · rfl
    · apply ContinuousLinearMap.ext;intro y;simp [a,mul_comm]
  have B:HasFDerivAt (fun t:ℝ×ℝ=>weakP x t.2) (a • ContinuousLinearMap.snd ℝ ℝ ℝ) z:=by
    convert B0 using 1
    · rfl
    · apply ContinuousLinearMap.ext;intro y;simp [a,mul_comm]
  have C:HasFDerivAt deltaTree (b • (ContinuousLinearMap.fst ℝ ℝ ℝ-ContinuousLinearMap.snd ℝ ℝ ℝ)) z:=
    deltaTree_deriv z (by change u- -u≠0;intro H;apply U;linarith)
  have D:HasFDerivAt (su2Counts x) _ z:=((A.const_mul 4).sub C).prodMk ((B.const_mul 4).add C)
  change (fderiv ℝ (su2Counts x) z (1,1)).1=_ ∧ (fderiv ℝ (su2Counts x) z (1,-1)).1=_
  rw [D.fderiv]
  have J:2*b=tau u:=by unfold b tau den;field_simp <;>ring
  simp [pairPlus,pairMinus,a,b,←J] <;>ring

theorem common_slope_jet:
    HasDerivAt (fun x=>tau (uPath x)) 12 0 ∧
    HasDerivAt (fun x=>x*P1Slope (uPath x)) 0 0:=by
  have U:HasDerivAt uPath (4*Real.sqrt 3/3) 0:=u_tangent
  have Z:uPath 0=u0:=by simp [uPath]
  have A:HasDerivAt tau (3*Real.sqrt 3) (uPath 0):=by rw [Z,←pCoefficient_u0];exact tau_deriv _
  have B:HasDerivAt (fun x:ℝ=>tau (uPath x)) 12 0:=by
    convert A.comp 0 U using 1
    · rfl
    · nlinarith [Real.sq_sqrt (by norm_num:0 ≤ (3:ℝ))]
  have C:DifferentiableAt ℝ P1Slope (uPath 0):=by
    unfold P1Slope
    exact (by fun_prop:DifferentiableAt ℝ (fun u:ℝ=>1/2-6*u^2) (uPath 0)).div
      ((den_deriv _).differentiableAt.pow _) (pow_ne_zero _ (denpos _).ne')
  have F:HasDerivAt (fun x:ℝ=>x*P1Slope (uPath x)) 0 0:=by
    convert (hasDerivAt_id (0:ℝ)).mul (C.comp 0 U.differentiableAt).hasDerivAt using 1
    · rfl
    · simp [Z,p1Slope_u0]
  exact ⟨B,F⟩

def gaudinRatio(x:ℝ):ℝ:=pairPlus x (uPath x)/pairMinus x (uPath x)
theorem gaudin_ratio_zero:gaudinRatio 0=4/3:=by
  simp [gaudinRatio,pairPlus,pairMinus,pSlope,uPath,tau_u0]
  norm_num

theorem actual_ratio_jet:HasDerivAt gaudinRatio 0 0:=by
  obtain ⟨B,F⟩:=common_slope_jet
  have P:HasDerivAt (fun x=>pairPlus x (uPath x)) 48 0:=by
    convert (B.add F).const_mul (4:ℝ) using 1
    · rfl
    · norm_num
  have M:HasDerivAt (fun x=>pairMinus x (uPath x)) 36 0:=by
    convert P.sub B using 1
    · rfl
    · norm_num
  have N:pairMinus 0 (uPath 0)≠0:=by simp [pairMinus,pSlope,uPath,tau_u0];norm_num
  have J:=P.div M N
  convert J using 1
  · rfl
  · simp [pairPlus,pairMinus,pSlope,uPath,tau_u0]
    norm_num

#print axioms su2_stationary
#print axioms actual_pair_gaudin
#print axioms sPath_jet
#print axioms actual_ratio_jet
end AdS5CFT4.Perturbative.DefectTransfer

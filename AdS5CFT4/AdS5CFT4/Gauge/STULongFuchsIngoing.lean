import AdS5CFT4.Gauge.STULongFuchsEFMode
/-! Actual full six-parameter ingoing analytic horizon mode
for original positive-T STU longitudinal linear equations.
The physical clock solves the genuine tortoise derivative,
the EF metric and all six matter amplitudes are analytic,
and the original constrained static equations hold throughout
a punctured band. This is not yet an AdS UV boundary problem. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU Set
open AdS5CFT4.Gauge.FuchsTaylor
theorem actual_regular_ingoing_mode{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    {s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:Fin 6→ℂ):
    ∃y:ℝ→State15,∃P:CoupledProfile,∃χ:ℝ→ℝ,∃G:ℝ→Matrix N N ℂ,∃m:Fin 6→ℝ→ℂ,
      PhysicalProfile P Q h∧P.s=s∧P.k=(k:ℂ)∧profileState P=frobState Q h s y∧
      AnalyticAt ℝ y 0∧y 0=physicalSeed Q h s (k:ℂ) a∧
      (∀i j:N,AnalyticAt ℝ (fun x=>G x i j) 0)∧
      (∀i:Fin 6,AnalyticAt ℝ (m i) 0∧m i 0=a i)∧
      ∃δ>0,∀ x:ℝ, 0 < x → x < δ →
        let r:=h+x
        consAt P Q h r∧actualScalarCondition P r∧actualAxionCondition P r∧
        HasDerivAt χ (cEF Q r/fEF Q (horizonM Q h) 1 r) r∧
        Complex.exp (-s*(χ r:ℂ)) • efPert (rootP Q r) (cEF Q r) (fEF Q (horizonM Q h) 1 r)
          (P.tt r) (P.tz r) (P.zz r)=G x∧
        ∀i:Fin 6,Complex.exp (-s*(χ r:ℂ))*profileState P r (valIndex i)=m i x:=by
  obtain ⟨y,Y,y0,P,PP,PS,PK,SP,δ,δp,J⟩:=actual_frob_original_rows hp qp temp hs hk a
  obtain ⟨B,Ba,B0,ε,εp,T⟩:=actual_analytic_tortoise hp qp temp
  obtain ⟨q,qa,η,ηp,U⟩:=analytic_divided_difference (analyticAt_pi_iff.mp Y 0)
  have U0:y 0 0=0:=by rw [y0];rfl
  let G:=efRegularRead Q h s y B q
  let m:=fun (i:Fin 6) (x:ℝ)=>regularPhase s B x*y x (valIndex i)
  let χ:=physicalTortoise Q h B
  refine ⟨y,P,χ,G,m,PP,PS,PK,SP,Y,y0,actual_ef_read_analytic hp qp temp s Y Ba qa,?_,
    min δ (min ε η),lt_min δp (lt_min εp ηp),?_⟩
  · intro i
    refine ⟨analytic_matter_read s Ba Y i,?_⟩
    unfold m regularPhase
    rw [B0,ofReal_zero,mul_zero,Complex.exp_zero,one_mul,y0]
    exact (seed_values (physicalHor Q h h) s (Complex.I*(k:ℂ)) (horNu Q h s) a i).1
  · intro x xp H
    dsimp only
    have xδ:x<δ:=H.trans_le (min_le_left ..)
    have xε:x<ε:=H.trans_le ((min_le_right ..).trans (min_le_left ..))
    have xη:x<η:=H.trans_le ((min_le_right ..).trans (min_le_right ..))
    have R:h+x∈Ioo h (h+δ):=⟨by linarith,by linarith⟩
    have E:=J (h+x) R
    refine ⟨E.1,E.2.1,E.2.2,T (h+x) R.1 (by linarith),?_,?_⟩
    · have V:=U x (by simpa [Real.norm_eq_abs,abs_of_pos xp] using xη)
      simp only [zero_add,U0,zero_add,RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_eq_mul] at V
      have A:=congrFun SP (h+x)
      have A0:=congrFun A (0:Fin 15);have A1:=congrFun A (1:Fin 15);have A2:=congrFun A (2:Fin 15)
      change P.tt (h+x)=frobState Q h s y (h+x) 0 at A0
      change P.tz (h+x)=frobState Q h s y (h+x) 1 at A1
      change P.zz (h+x)=frobState Q h s y (h+x) 2 at A2
      rw [A0,A1,A2]
      exact actual_regular_ef_read hp qp temp s y B q xp V
    · intro i
      rw [SP]
      exact actual_regular_matter_read hp qp s y B x i
#print axioms actual_regular_ingoing_mode
end AdS5CFT4.Gauge.STULongDual

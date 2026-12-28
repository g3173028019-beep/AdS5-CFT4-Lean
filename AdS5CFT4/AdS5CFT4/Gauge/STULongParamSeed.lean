import AdS5CFT4.Gauge.STULongParamHorizonRows
/-! The actual ingoing physical seed is continuous as the
three R charges vary from distinct positive values to zero. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter AdS5CFT4.Gauge.UniformRadial
open scoped Topology
theorem radial_family_cont_at_zero{f:ℝ→ParamQ→ℂ}(H:RA f):Continuous (f 0):=by
  obtain ⟨F,A,B⟩:=H
  have E:(fun q=>F 0 q)=f 0:=funext B.self_of_nhds
  exact E ▸ (F 0).continuous
theorem param_seed_cont(c:Fin 6→ℂ):Continuous (fun q:ParamQ=>physicalSeed (paramQ q) 1 2 4 c):=by
  have H:=param_hor_analytic
  have A:=radial_family_cont_at_zero H.A
  have C:=radial_family_cont_at_zero H.C
  have B:=radial_family_cont_at_zero H.Bp
  have X (i:N):=radial_family_cont_at_zero (H.xp i)
  have Q (i:N):=radial_family_cont_at_zero (H.q i)
  have Y (i:N):=radial_family_cont_at_zero (H.Y0 i)
  have V:=param_ν_cont
  have SB:Continuous (fun q=>seedB (pH 0 q) c):=by unfold seedB;fun_prop
  have SQ:Continuous (fun q=>seedQ (pH 0 q) c):=by unfold seedQ;fun_prop
  have R (q:ParamQ):0<(horNu (paramQ q) 1 2).re:=horNu_positive (by norm_num) (param_charge_pos q) (param_temp_pos q) (by norm_num)
  have R1 (q:ParamQ):horNu (paramQ q) 1 2+1≠0:=by intro E;have Z:=congrArg Complex.re E;norm_num at Z;linarith [R q]
  have Rh (q:ParamQ):horNu (paramQ q) 1 2+1/2≠0:=by intro E;have Z:=congrArg Complex.re E;norm_num [Complex.div_re,Complex.normSq] at Z;linarith [R q]
  have SV:Continuous (fun q=>seedV (pH 0 q) 2 (horNu (paramQ q) 1 2) c):=by
    exact ((A.neg.mul V).mul SQ).div ((continuous_const (y:=(2:ℂ))).mul (V.add continuous_const))
      (fun q=>mul_ne_zero (by norm_num) (R1 q))
  have SW:Continuous (fun q=>seedW (pH 0 q) 2 (I*4) (horNu (paramQ q) 1 2) c):=by
    exact (((((continuous_const (y:=I*4)).mul V).mul SV).div C pH_C0).sub
      ((continuous_const (y:=(2:ℂ))).mul SB)).div ((continuous_const (y:=(2:ℂ))).mul (V.add continuous_const))
      (fun q=>mul_ne_zero (by norm_num) (Rh q))
  have E (q:ParamQ):pH 0 q=physicalHor (paramQ q) 1 1:=by simp [pH]
  apply continuous_pi
  intro i
  simp only [physicalSeed,←E,horizonSeed]
  fin_cases i
  · exact continuous_const
  · exact SV
  · exact SW
  · exact continuous_const
  · exact V.mul continuous_const
  · exact continuous_const
  · exact V.mul continuous_const
  · exact continuous_const
  · exact V.mul continuous_const
  · exact continuous_const
  · exact V.mul continuous_const
  · exact continuous_const
  · exact V.mul continuous_const
  · exact continuous_const
  · exact V.mul continuous_const
#print axioms param_seed_cont
end AdS5CFT4.Gauge.STULongDual

import AdS5CFT4.Gauge.STULongUVGlobalPhysical
import AdS5CFT4.Gauge.STULongBoundaryCurrent
/-! True UV Maxwell source: the original covariant F_tz from
the independently verified 3D dual axion Hodge field is
−ρY ψ'/D. It equals the actual weighted velocity times an
explicit rational coefficient tending to one. Not the
value/log-subtracted dual axion itself. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
def uvAxionVelocity(a:State15)(i:N):ℂ:=![a 10,a 12,a 14] i
def uvMaxwellCurl(Q:Charge)(M t:ℝ)(a:State15)(i:N):ℂ:=
  -(aUV Q M t/(bUV Q t i)^2:ℝ)*uvAxionVelocity a i
theorem actual_uv_curl_read{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r)
    (a:State15)(i:N):
    uvMaxwellCurl Q M (1/r) a i=
      -(rhoRat Q r*yRat Q r i/dRat Q M r:ℝ)*
      ((stateFields 0 0 (uvHatToStatic ((1/r:ℝ):ℂ) a)).q i).dr:=by
  have A:=actual_aUV Q M rp
  have P:=actual_pUV Q rp
  have C (j:N):bUV Q (1/r) j≠0:=by
    unfold bUV
    have H:=qp j
    positivity
  have PP:pUV Q (1/r)≠0:=by unfold pUV;exact mul_ne_zero (mul_ne_zero (C 0) (C 1)) (C 2)
  have AA:aUV Q M (1/r)≠0:=by intro E;rw [A,E,mul_zero] at ap;exact lt_irrefl 0 ap
  unfold uvMaxwellCurl uvAxionVelocity rhoRat yRat dRat
  rw [A,P,actual_bUV Q rp i]
  fin_cases i <;>norm_num [stateFields,uvHatToStatic,uvToStatic,uvWeight] <;>push_cast <;>
    field_simp [ofReal_ne_zero.mpr rp.ne',ofReal_ne_zero.mpr (C 0),ofReal_ne_zero.mpr (C 1),
      ofReal_ne_zero.mpr (C 2),ofReal_ne_zero.mpr PP,ofReal_ne_zero.mpr AA] <;>ring
theorem actual_uv_maxwell_source_limit(Q:Charge)(M:ℝ){y:ℝ→State15}{src:UVSources}
    (S:Tendsto (fun t=>uvSourceRead (y t)) (𝓝[>] (0:ℝ)) (𝓝 src))(i:N):
    Tendsto (fun t:ℝ=>uvMaxwellCurl Q M t (y t) i) (𝓝[>] (0:ℝ)) (𝓝 (src (i.addNat 5))):=by
  have A:ContinuousAt (aUV Q M) 0:=by unfold aUV pUV bUV;fun_prop
  have B:ContinuousAt (fun t=>bUV Q t i) 0:=by unfold bUV;fun_prop
  have C:(bUV Q 0 i)^2≠0:=by norm_num [bUV]
  have E:Tendsto (fun t:ℝ=>((aUV Q M t/(bUV Q t i)^2:ℝ):ℂ)) (𝓝[>] 0) (𝓝 1):=by
    have H:=(Complex.continuous_ofReal.continuousAt.comp (A.div (B.pow 2) C)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simpa [aUV,pUV,bUV,Function.comp_def] using H
  have T:Tendsto (fun t=> -uvAxionVelocity (y t) i) (𝓝[>] (0:ℝ)) (𝓝 (src (i.addNat 5))):=by
    fin_cases i
    · exact tendsto_pi_nhds.mp S (5:Fin 8)
    · exact tendsto_pi_nhds.mp S (6:Fin 8)
    · exact tendsto_pi_nhds.mp S (7:Fin 8)
  have L:=E.mul T
  rw [one_mul] at L
  apply L.congr'
  filter_upwards [] with t
  unfold uvMaxwellCurl
  push_cast
  ring
#print axioms actual_uv_curl_read
#print axioms actual_uv_maxwell_source_limit
end AdS5CFT4.Gauge.STULongDual

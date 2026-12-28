import AdS5CFT4.SUSY.DoubleQAdjointCasimir
/-! A literal finite-N free protected two-letter class. Both letters
are the same physical scalar, exterior degree two and excluding
the selected fermion index 0. The actual adjoint color trace tensor
is nonzero, gauge invariant and symmetric. Its independent harmonic
readout obstructs exactness even in the unrestricted complex. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Matrix Finset
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
def scalarTraceTwo{N:ℕ}(hN:0<N)(s:Finset (Fin 4)):ColorDouble N:=
 colPair s s 0 0 ⊗ₜ[ℂ] adjCasimir hN
lemma scalarPair_h(s:Finset (Fin 4))(h0:(0:Fin 4)∉s):hTwo (colPair s s 0 0)=0:=by
 rw [←colPair_basis,hTwo_basis]
 simp [dEig,pairOcc,hEig,col_a,h0]
lemma scalarPair_swap(s:Finset (Fin 4))(hs:s.card=2):gradedSwap (colPair s s 0 0)=colPair s s 0 0:=by
 have H:parityOp (colState s 0)=paritySign false • colState s 0:=by
  rw [colState,parity_read]
  simp [hs,paritySign]
 rw [colPair,gradedSwap_eigen false false _ _ H H]
 simp [swapSign]
theorem scalarTraceTwo_physical{N:ℕ}(hN:0<N)(s:Finset (Fin 4))(hs:s.card=2):
 colorPhysical (actualSU N) (scalarTraceTwo hN s):=by
 have C:central (colState s 0)=0:=col_physical s hs 0
 refine ⟨?_,?_,?_,?_⟩
 · rw [scalarTraceTwo,letterLift_read,colPair,cLeft_read,C,TensorProduct.zero_tmul,TensorProduct.zero_tmul]
 · rw [scalarTraceTwo,letterLift_read,colPair,cRight_read,C,TensorProduct.tmul_zero,TensorProduct.zero_tmul]
 · rw [scalarTraceTwo,totalSwap_read,scalarPair_swap s hs,adjCasimir_swap]
 · intro g hg
   rw [scalarTraceTwo,gaugeAct_read,adjCasimir_conj]
theorem scalarTraceTwo_harmonic{N:ℕ}(hN:0<N)(s:Finset (Fin 4))(h0:(0:Fin 4)∉s):
 letterLift N hTwo (scalarTraceTwo hN s)=0:=by
 rw [scalarTraceTwo,letterLift_read,scalarPair_h s h0,TensorProduct.zero_tmul]
theorem scalarTraceTwo_closed{N:ℕ}(hN:0<N)(s:Finset (Fin 4))(h0:(0:Fin 4)∉s):
 letterLift N qTwo (scalarTraceTwo hN s)=0:=by
 have H:=color_h_zero_proj _ (scalarTraceTwo_harmonic hN s h0)
 rw [←H]
 exact color_proj_closed _
def colorReadScalar(N:ℕ)(s:Finset (Fin 4)):ColorDouble N→ₗ[ℂ] ColorPair N:=
 (TensorProduct.lid ℂ (ColorPair N)).toLinearMap.comp
   (TensorProduct.map (doubleCoord (pairOcc s s 0 0)) LinearMap.id)
theorem scalarTraceTwo_read{N:ℕ}(hN:0<N)(s:Finset (Fin 4)):
 colorReadScalar N s (scalarTraceTwo hN s)=adjCasimir hN:=by
 simp only [colorReadScalar,scalarTraceTwo,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,
   LinearEquiv.coe_coe,TensorProduct.lid_tmul,←colPair_basis,doubleCoord_basis,if_true,one_smul]
theorem scalarTraceTwo_nonzero{N:ℕ}(hN:0<N)(s:Finset (Fin 4))(i j:Fin N)(hij:i≠j):
 scalarTraceTwo hN s≠0:=by
 intro E
 have H:=scalarTraceTwo_read hN s
 rw [E,map_zero] at H
 exact adjCasimir_nonzero hN i j hij H.symm
theorem scalarTraceTwo_not_exact{N:ℕ}(hN:0<N)(s:Finset (Fin 4))(h0:(0:Fin 4)∉s)
 (i j:Fin N)(hij:i≠j):¬∃u:ColorDouble N,letterLift N qTwo u=scalarTraceTwo hN s:=by
 rintro ⟨u,hu⟩
 have E:=congrArg (letterLift N dProj) hu
 rw [color_proj_exact_zero,color_h_zero_proj _ (scalarTraceTwo_harmonic hN s h0)] at E
 exact scalarTraceTwo_nonzero hN s i j hij E.symm
theorem scalarTraceTwo_dimension{N:ℕ}(hN:0<N)(s:Finset (Fin 4)):
 letterLift N (doubleOp energy) (scalarTraceTwo hN s)=(2:ℂ) • scalarTraceTwo hN s:=by
 rw [scalarTraceTwo,letterLift_read,pair_energy,←TensorProduct.smul_tmul']
 norm_num
#print axioms scalarTraceTwo_physical
#print axioms scalarTraceTwo_harmonic
#print axioms scalarTraceTwo_closed
#print axioms scalarTraceTwo_nonzero
#print axioms scalarTraceTwo_not_exact
#print axioms scalarTraceTwo_dimension
end AdS5CFT4.SUSY.Singleton.IndexDifferential

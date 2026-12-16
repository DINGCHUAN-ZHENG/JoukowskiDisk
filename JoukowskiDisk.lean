/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import JoukowskiDisk.Fibers
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # Boundary conjugation on the disk and the Euclidean two-sphere -/
@[expose] public section
noncomputable section
namespace JoukowskiDisk
open scoped ComplexConjugate
open Function Metric

abbrev Disk := ClosedDisk 1
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := ↥(Metric.sphere (0 : Space) 1)

theorem compactDisk : CompactSpace Disk := by
  exact isCompact_iff_compactSpace.mp (show IsCompact {z : ℂ | ‖z‖ ≤ 1} by
    simpa [Metric.closedBall, dist_zero_right] using (isCompact_closedBall (0 : ℂ) 1))

/-- Identify the two boundary points exchanged by conjugation. -/
def boundary : Setoid Disk where
  r z w := z.val = w.val ∨ (‖w.val‖ = 1 ∧ z.val = conj w.val)
  iseqv := by
    refine ⟨fun z => Or.inl rfl, ?_, ?_⟩
    · intro z w h
      exact (joukSphere_fibers w z).mp ((joukSphere_fibers z w).mpr h).symm
    · intro z w v h h'
      exact (joukSphere_fibers z v).mp
        (((joukSphere_fibers z w).mpr h).trans ((joukSphere_fibers w v).mpr h'))

def diskMap (z : Disk) : RoundBase := joukSphere z.val

theorem disk_quotient : Topology.IsQuotientMap diskMap := by
  let _ := compactDisk
  have hc : Continuous diskMap := joukSphere_continuous.comp continuous_subtype_val
  exact hc.isClosedMap.isQuotientMap hc (fun p => joukSphere_surjective p)

def induced : Quotient boundary → RoundBase :=
  Quotient.lift diskMap (fun z w h => (joukSphere_fibers z w).mpr h)

theorem induced_bijective : Bijective induced := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ z =>
      induction y using Quotient.inductionOn with
      | _ w => exact fun h => Quotient.sound ((joukSphere_fibers z w).mp h)
  · intro p
    obtain ⟨z, hz⟩ := joukSphere_surjective p
    exact ⟨Quotient.mk boundary z, hz⟩

def quotientRound : Quotient boundary ≃ₜ RoundBase := by
  let _ : CompactSpace Disk := compactDisk
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective induced induced_bijective)
  exact continuous_quot_lift _ (joukSphere_continuous.comp continuous_subtype_val)

theorem on_sphere (v : Space) :
    v ∈ Metric.sphere (0 : Space) 1 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, one_pow]

def coords (p : RoundBase) : Space := !₂[p.val.1.re, p.val.1.im, p.val.2]

/-- From complex and height coordinates to the metric sphere. -/
def toSphere : RoundBase ≃ₜ Sphere where
  toFun p := ⟨coords p, (on_sphere _).mpr (by
    change p.val.1.re ^ 2 + p.val.1.im ^ 2 + p.val.2 ^ 2 = 1
    simpa [Complex.normSq_apply, pow_two] using p.property)⟩
  invFun v := ⟨(⟨v.val 0, v.val 1⟩, v.val 2), by
    simpa [Complex.normSq_apply, pow_two] using (on_sphere _).mp v.property⟩
  left_inv p := rfl
  right_inv v := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold coords
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (show Continuous fun v : Sphere => (v.val 0, v.val 1) by fun_prop)
    · fun_prop

/-- The spherical Joukowski parametrization induces the quotient homeomorphism. -/
def quotientSphere : Quotient boundary ≃ₜ Sphere := quotientRound.trans toSphere

theorem quotientSphere_mk (z : Disk) :
    quotientSphere (Quotient.mk boundary z) = toSphere (joukSphere z.val) := rfl

theorem interior_unique (z w : Disk) (hw : ‖w.val‖ < 1) (h : diskMap z = diskMap w) :
    z = w := by
  apply Subtype.ext
  exact ((joukSphere_fibers z w).mp h).resolve_right fun h' => hw.ne h'.1

end JoukowskiDisk

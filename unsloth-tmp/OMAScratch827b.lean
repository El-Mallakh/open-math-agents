import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1
import Mathlib
open Finset EuclideanGeometry Erdos827
example : ℝ² = EuclideanSpace ℝ (Fin 2) := rfl
#check (fun (S : Finset ℝ²) => (S : Set (EuclideanSpace ℝ (Fin 2))))

"""
    OSRIntegrationBase

Rule-based integration with the OpenSymbolicRules (RUBI) rules, for any symbolic package.
What it needs of one is a `Kernel`: see `kernel.jl` for the interface. The packages that
use it (SymJOSR, SymbolicUtilsOSR) supply a kernel and its pattern matcher.
"""
module OSRIntegrationBase

import JSON, CodecZlib, Downloads, Scratch, Tar
using Artifacts: @artifact_str

include("kernel.jl")
include("numeric.jl")
include("osr.jl")
include("algebra.jl")
include("functions.jl")
include("functions2.jl")
include("special.jl")
include("exponential.jl")
include("logarithm.jl")
include("structure.jl")
include("normalize.jl")
include("sqrtdenominators.jl")
include("euler.jl")
include("linear.jl")
include("derivdivides.jl")
include("fractional.jl")
include("apart.jl")
include("radicals.jl")
include("simpler.jl")
include("substfor.jl")
include("pseudobinomial.jl")
include("hostrules.jl")
include("polynomialin.jl")
include("powervariable.jl")
include("patterns.jl")
include("driver.jl")
include("fetch.jl")
include("partial.jl")

end
